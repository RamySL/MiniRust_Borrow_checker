(* Once you are done writing the code, remove this directive,
   whose purpose is to disable several warnings. [@@@warning "-26-27"]
*)

open Type
open Minimir
open Active_borrows

(* This function computes the set of alive lifetimes at every program point. *)
let compute_lft_sets prog mir : lifetime -> PpSet.t =
  (* The [outlives] variable contains all the outlives relations between the
    lifetime variables of the function. *)
  let outlives = ref LMap.empty in

  (* Helper functions to add outlives constraints. *)
  let add_outlives (l1, l2) = outlives := add_outlives_edge l1 l2 !outlives in
  let unify_lft l1 l2 =
    add_outlives (l1, l2);
    add_outlives (l2, l1)
  in

  (* First, we add in [outlives] the constraints implied by the type of locals. *)
  Hashtbl.iter
    (fun _ typ -> outlives := outlives_union !outlives (implied_outlives prog typ))
    mir.mlocals;

  (* Then, we add the outlives relations needed for the instructions to be safe. *)

  (* TODO: generate these constraints by
       - unifying types that need be equal (note that MiniRust does not support subtyping, that is,
         if a variable x: &'a i32 is used as type &'b i32, then this requires that lifetimes 'a and
         'b are equal),
       - adding constraints required by function calls,
       - generating constraints corresponding to reborrows. More precisely, if we create a borrow
         of a place that dereferences  borrows, then the lifetime of the borrow we
         create should be shorter than the lifetimes of the borrows the place dereference.
         For example, if x: &'a &'b i32, and we create a borrow y = &**x of type &'c i32,
         then 'c should be shorter than 'a and 'b.

    SUGGESTION: use functions [typ_of_place], [fields_types_fresh] and [fn_prototype_fresh].
  *)
  let rec unify_types ty1 ty2 =
    match ty1, ty2 with
    | Tunit, Tunit | Ti32, Ti32 | Tbool, Tbool -> ()
    | Tstruct (id1, lfts1), Tstruct (id2, lfts2) when id1 = id2 ->
        List.iter2 unify_lft lfts1 lfts2
    | Tborrow (lft1, _mut1, inner1), Tborrow (lft2, _mut2, inner2) ->
        unify_lft lft1 lft2;
        unify_types inner1 inner2
    | _ -> ()
  in
  (* [lifetimes_of_derefs pl] returns all lifetimes that appear on borrows that are
     dereferenced when evaluating [pl]. *)
  let rec lifetimes_of_derefs pl =
    match pl with
    | PlDeref pl0 -> (
        let lfts_down = lifetimes_of_derefs pl0 in
        let typ_pl0 = typ_of_place prog mir pl0 in
        match typ_pl0 with
        | Tborrow (lft_base, _, _) -> LSet.add lft_base lfts_down
        | _ -> lfts_down)
    | PlField (pl0, _) -> lifetimes_of_derefs pl0
    | PlLocal _ -> LSet.empty
  in

  (* Walk over all instructions. *)
  Array.iter
    (fun (instr, _loc) ->
      let borrow_reborrow dest_lft pl =
        (* For every lifetime encountered behind a deref in [pl], add edge base → dest *)
        LSet.iter
          (fun base_lft -> add_outlives (base_lft, dest_lft))
          (lifetimes_of_derefs pl)
      in
      match instr with
      | Iassign (pl_dest, rv, _) -> (
          let dest_typ = typ_of_place prog mir pl_dest in
          match rv with
          | RVplace pl_src -> unify_types dest_typ (typ_of_place prog mir pl_src)
          | RVborrow (_, pl_src) -> (
              (* Build the expected type of the rvalue then unify. *)
              let src_typ = typ_of_place prog mir pl_src in
              match dest_typ with
              | Tborrow (lft_dest, _mut_dest, inner_dest) ->
                  (* Unify the referent types and register re‑borrow constraints. *)
                  unify_types inner_dest src_typ;
                  borrow_reborrow lft_dest pl_src
              | _ ->
                  (* Should not happen: the MIR is well‑typed by construction. *)
                  ())
          | RVbinop (_, pl1, pl2) ->
              let t1 = typ_of_place prog mir pl1 in
              let t2 = typ_of_place prog mir pl2 in
              unify_types t1 t2;
              unify_types dest_typ t1
          | RVunop (_, pl1) -> unify_types dest_typ (typ_of_place prog mir pl1)
          | RVmake (sid, pls) ->
              let field_tys, struct_ty = fields_types_fresh prog sid in
              unify_types dest_typ struct_ty;
              List.iter2
                (fun pl ty_field -> unify_types ty_field (typ_of_place prog mir pl))
                pls field_tys
          | RVunit | RVconst _ -> ())
      | Icall (fname, arg_pls, ret_pl, _) ->
          let param_tys, ret_ty, outlvs = fn_prototype_fresh prog fname in
          List.iter (fun (l1, l2) -> add_outlives (l1, l2)) outlvs;
          (* Unify parameters *)
          List.iter2
            (fun pl arg_ty -> unify_types arg_ty (typ_of_place prog mir pl))
            arg_pls param_tys;
          (* Unify return type *)
          unify_types (typ_of_place prog mir ret_pl) ret_ty
      | _ -> ())
    mir.minstrs;

  (*fin todo*)

  (* The [living] variable contains constraints of the form "lifetime 'a should be
    alive at program point p". *)
  let living : PpSet.t LMap.t ref = ref LMap.empty in

  (* Helper function to add living constraint. *)
  let add_living pp l =
    living :=
      LMap.update l
        (fun s -> Some (PpSet.add pp (Option.value s ~default:PpSet.empty)))
        !living
  in

  (* Run the live local analysis. See module Live_locals for documentation. *)
  let live_locals = Live_locals.go mir in

  (* TODO: generate living constraints:
     - Add living constraints corresponding to the fact that liftimes appearing free
       in the type of live locals at some program point should be alive at that
       program point.
     - Add living constraints corresponding to the fact that generic lifetime variables
       (those in [mir.mgeneric_lfts]) should be alive during the whole execution of the
       function.
  *)

  (* 1 °)  Every generic lifetime is alive for the whole body. *)
  Array.iteri
    (fun lbl _instr ->
      let pp = PpLocal lbl in
      List.iter (fun lft -> add_living pp lft) mir.mgeneric_lfts)
    mir.minstrs;

  (* 2 °)  If a local is “live” (in the liveness‑analysis sense) at a program
       point, then all the lifetimes appearing freely in its type must be alive
       at that same point. *)
  Array.iteri
    (fun lbl _instr ->
      let live_here = live_locals lbl in
      let pp = PpLocal lbl in
      LocSet.iter
        (fun lcl ->
          let typ_lcl = Hashtbl.find mir.mlocals lcl in
          LSet.iter (add_living pp) (free_lfts typ_lcl))
        live_here)
    mir.minstrs;

  (*fin todo*)

  (* If [lft] is a generic lifetime, [lft] is always alive at [PpInCaller lft]. *)
  List.iter (fun lft -> add_living (PpInCaller lft) lft) mir.mgeneric_lfts;

  (* Now, we compute lifetime sets by finding the smallest solution of the constraints, using 
    the
    Fix library. *)
  let module Fix = Fix.Fix.ForType (struct type t = lifetime end) (Fix.Prop.Set (PpSet))
  in
  Fix.lfp (fun lft lft_sets ->
      LSet.fold
        (fun lft acc -> PpSet.union (lft_sets lft) acc)
        (Option.value ~default:LSet.empty (LMap.find_opt lft !outlives))
        (Option.value ~default:PpSet.empty (LMap.find_opt lft !living)))

let borrowck prog mir =
  (* We check initializedness requirements for every instruction. *)
  let uninitialized_places = Uninitialized_places.go prog mir in
  Array.iteri
    (fun lbl (instr, loc) ->
      let uninit : PlaceSet.t = uninitialized_places lbl in

      let check_initialized pl =
        if PlaceSet.exists (fun pluninit -> is_subplace pluninit pl) uninit then
          Error.error loc "Use of a place which is not fully initialized at this point."
      in

      (match instr with
      | Iassign (pl, _, _) | Icall (_, _, pl, _) -> (
          match pl with
          | PlDeref pl0 ->
              if PlaceSet.mem pl0 uninit then
                Error.error loc "Writing into an uninitialized borrow."
          | PlField (pl0, _) ->
              if PlaceSet.mem pl0 uninit then
                Error.error loc "Writing into a field of an uninitialized struct."
          | _ -> ())
      | _ -> ());

      match instr with
      | Iassign (_, RVplace pl, _) | Iassign (_, RVborrow (_, pl), _) ->
          check_initialized pl
      | Iassign (_, RVbinop (_, pl1, pl2), _) ->
          check_initialized pl1;
          check_initialized pl2
      | Iassign (_, RVunop (_, pl), _) | Iif (pl, _, _) -> check_initialized pl
      | Iassign (_, RVmake (_, pls), _) | Icall (_, pls, _, _) ->
          List.iter check_initialized pls
      | Ireturn -> check_initialized (PlLocal Lret)
      | Iassign (_, (RVunit | RVconst _), _) | Ideinit _ | Igoto _ -> ())
    mir.minstrs;

  (* We check the code honors the non-mutability of shared borrows. *)
  Array.iteri
    (fun _ (instr, loc) ->
      (* TODO: check that we never write to shared borrows, and that we never create mutable borrows
        below shared borrows. Function [place_mut] can be used to determine if a place is mutable, i.e., if it
        does not dereference a shared borrow. *)
      match instr with
      | Iassign (_, RVborrow (mut, pl), _) ->
          if mut = Mut && place_mut prog mir pl != Mut then
            Error.error loc
              "Cannot create a mutable borrow of a place behind a shared borrow."
      | Iassign (pl, _, _) ->
          (* Check if we're writing to a place that dereferences a shared borrow *)
          if contains_deref_borrow pl && place_mut prog mir pl != Mut then
            Error.error loc
              "Cannot write to a place behind a shared borrow. The place must be mutable."
      | Icall (_, _, pl, _) ->
          if place_mut prog mir pl != Mut then
            Error.error loc
              "Cannot write to a place behind a shared borrow through function call."
      | Ideinit _ | Igoto _ | Iif _ | Ireturn -> ())
    mir.minstrs;
  (*fin todo*)
  let lft_sets = compute_lft_sets prog mir in
  (* TODO: check that outlives constraints declared in the prototype of the function are
    enough to ensure safety. I.e., if [lft_sets lft] contains program point [PpInCaller lft'], this
    means that we need that [lft] be alive when [lft'] dies, i.e., [lft'] outlives [lft]. This relation
    has to be declared in [mir.outlives_graph]. *)
  List.iter
    (fun big_lft ->
      let pts = lft_sets big_lft in
      PpSet.iter
        (function
          | PpInCaller small_lft ->
              if
                List.mem big_lft mir.mgeneric_lfts && List.mem small_lft mir.mgeneric_lfts
              then
                (* Is [big_lft] declared to outlive [small_lft] ? *)
                let declared =
                  match LMap.find_opt big_lft mir.moutlives_graph with
                  | None -> false
                  | Some s -> LSet.mem small_lft s
                in
                if not declared then
                  Error.error mir.mloc "There is a missing lifetime constrainte"
          | _ -> ())
        pts)
    mir.mgeneric_lfts;
  (*fin todo*)
  (* We check that we never perform any operation which would conflict with an existing
    borrows. *)
  let bor_active_at = Active_borrows.go prog lft_sets mir in
  Array.iteri
    (fun lbl (instr, loc) ->
      (* The list of bor_info for borrows active at this instruction. *)
      let active_borrows_info : bor_info list =
        List.map (get_bor_info prog mir) (BSet.to_list (bor_active_at lbl))
      in

      (* Does there exist a borrow of a place pl', which is active at program point [lbl],
        such that a *write* to [pl] conflicts with this borrow?

         If [pl] is a subplace of pl', then writing to [pl] is always conflicting, because
        it is aliasing with the borrow of pl'.

         If pl' is a subplace of [pl], the situation is more complex:
           - if pl' involves as many dereferences as [pl] (e.g., writing to [x.f1] while
            [x.f1.f2] is borrowed), then the write to [pl] will overwrite pl', hence this is
            conflicting.
           - BUT, if pl' involves more dereferences than [pl] (e.g., writing to [x.f1] while
            [*x.f1.f2] is borrowed), then writing to [pl] will *not* modify values accessible
            from pl'. Hence, subtlely, this is not a conflict. *)
      let conflicting_borrow_no_deref pl =
        List.exists
          (fun bi -> is_subplace pl bi.bplace || is_subplace_no_deref bi.bplace pl)
          active_borrows_info
      in

      (match instr with
      | Iassign (pl, _, _) | Icall (_, _, pl, _) ->
          if conflicting_borrow_no_deref pl then
            Error.error loc "Assigning a borrowed place."
      | Ideinit (l, _) ->
          if conflicting_borrow_no_deref (PlLocal l) then
            Error.error loc
              "A local declared here leaves its scope while still being borrowed."
      | Ireturn ->
          Hashtbl.iter
            (fun l _ ->
              match l with
              | Lparam p ->
                  if conflicting_borrow_no_deref (PlLocal l) then
                    Error.error loc
                      "When returning from this function, parameter `%s` is still \
                       borrowed."
                      p
              | _ -> ())
            mir.mlocals
      | _ -> ());

      (* Variant of [conflicting_borrow_no_deref]: does there exist a borrow of a place pl',
        which is active at program point [lbl], such that a *read* to [pl] conflicts with this
      borrow? In addition, if parameter [write] is true, we consider an operation which is
        both a read and a write. *)
      let conflicting_borrow write pl =
        List.exists
          (fun bi ->
            (bi.bmut = Mut || write)
            && (is_subplace pl bi.bplace || is_subplace bi.bplace pl))
          active_borrows_info
      in

      (* Check a "use" (copy or move) of place [pl]. *)
      let check_use pl =
        let consumes = not (typ_is_copy prog (typ_of_place prog mir pl)) in
        if conflicting_borrow consumes pl then
          Error.error loc "A borrow conflicts with the use of this place.";
        if consumes && contains_deref_borrow pl then
          Error.error loc "Moving a value out of a borrow."
      in

      match instr with
      | Iassign (_, RVplace pl, _) -> check_use pl
      | Iassign (_, RVunop (_, pl), _) -> check_use pl
      | Iassign (_, RVbinop (_, pl1, pl2), _) ->
          check_use pl1;
          check_use pl2
      | Iassign (_, RVmake (_, pls), _) -> List.iter check_use pls
      | Iassign (_, RVborrow (mut, pl), _) when conflicting_borrow (mut = Mut) pl ->
          Error.error loc "There is a borrow conflicting this borrow."
          (* TODO: complete the other cases*)
      | Icall (_, arg_pls, _, _) -> List.iter check_use arg_pls
      | Iif (pl_cond, _, _) -> check_use pl_cond
      | Ireturn -> check_use (PlLocal Lret)
      | _ -> ()) (*fin todo*)
    mir.minstrs
