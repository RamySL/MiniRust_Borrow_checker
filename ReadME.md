# Rapport : Implémentation de certaines fonctionnalitées du borrowchecker
### Réalisé par : Ramy SAIL, LDD3 magistère

## Introduction

Ce rapport détaille mon implémentation des `todo` pour le fichier central  dans le vérificateur d'emprunt (borrow checker) pour MiniRust. Le borrow checker est un composant fondamental qui garantit la sécurité mémoire sans nécessiter de garbage collector, en détectant à la compilation les erreurs qui pourraient causer des problèmes à l'exécution.

## 1. Génération des contraintes d'outlives

### Objectif
Générer des contraintes de survie ("outlives") entre les durées de vie, indiquant qu'une durée de vie doit être plus longue qu'une autre.

### Réalisation
J'ai implémenté cette fonctionnalité à travers plusieurs fonctions clés :

- **unify_types** : Cette fonction unifie récursivement deux types en générant des contraintes d'égalité entre leurs durées de vie. Elle traite les types primitifs, les structures et les emprunts.

- **lifetimes_of_derefs** : Cette fonction collecte les durées de vie des emprunts déréférencés lors de l'évaluation d'une place, élément essentiel pour le traitement des réemprunts.

- **borrow_reborrow** : Cette fonction établit les contraintes nécessaires quand un nouvel emprunt est créé à partir d'une place qui déréférence d'autres emprunts.

L'implémentation analyse chaque instruction du programme MIR, en générant les contraintes appropriées selon le type d'instruction (assignation, opération binaire/unaire, création de structure, appel de fonction).

## 2. Génération des contraintes de vie

### Objectif
Définir à quels points du programme chaque durée de vie doit être valide.

### Réalisation
J'ai implémenté deux règles fondamentales :

1. **Durées de vie génériques actives dans tout le corps de fonction** :
   - Pour chaque instruction du MIR, j'ajoute une contrainte indiquant que toutes les durées de vie génériques doivent être actives à ce point.
   - Cette règle garantit que les durées de vie paramétriques de la fonction sont valides durant toute son exécution.

2. **Durées de vie des types de variables locales vivantes** :
   - Pour chaque point du programme, j'identifie les variables locales vivantes à ce point.
   - Pour chaque variable vivante, j'extrais les durées de vie apparaissant dans son type.
   - J'ajoute des contraintes pour que ces durées de vie soient actives à ce point.

La fonction **add_living** est utilisée pour ajouter ces contraintes à l'ensemble des contraintes de vie.

## 3. Vérification des contraintes de mutabilité

### Objectif
Vérifier que le code respecte les règles de mutabilité de Rust, notamment qu'on ne modifie pas de données à travers des emprunts partagés.

### Réalisation
J'ai implémenté trois vérifications principales :

1. **Création d'emprunts mutables** :
   - Vérifie qu'on ne crée pas d'emprunt mutable à partir d'une place non mutable.
   - Utilise la fonction **place_mut** pour déterminer si une place est mutable.

2. **Écriture à des places non mutables** :
   - Vérifie qu'on n'écrit pas à une place qui déréférence un emprunt partagé.
   - Utilise **contains_deref_borrow** pour détecter les déréférencements d'emprunts.

3. **Appels de fonction avec places non mutables** :
   - Vérifie qu'on n'utilise pas une place non mutable comme destination pour le résultat d'un appel de fonction.

Cette implémentation garantit le principe fondamental de Rust : les emprunts partagés sont immuables.

## 4. Vérification des contraintes d'outlives déclarées

### Objectif
Vérifier que les contraintes de survie nécessaires entre les durées de vie génériques sont explicitement déclarées dans le prototype de la fonction.

### Réalisation
Pour cette vérification :

1. J'utilise **compute_lft_sets** pour déterminer, pour chaque durée de vie, l'ensemble des points où elle doit être active.

2. Pour chaque durée de vie générique :
   - Si cette durée de vie doit être active au point **PpInCaller** d'une autre durée de vie générique
   - Alors je vérifie que la relation de survie correspondante est déclarée dans **mir.moutlives_graph**
   - Si la relation n'est pas déclarée, une erreur est signalée

Cette vérification est essentielle pour garantir que les prototypes de fonction exposent correctement les contraintes nécessaires à leur utilisation sûre.

## 5. Vérification des conflits d'emprunts

### Objectif
Détecter les conflits potentiels entre les opérations et les emprunts actifs.

### Réalisation
J'ai implémenté cette vérification à travers plusieurs fonctions :

- **conflicting_borrow** : Détermine si une opération sur une place entre en conflit avec un emprunt actif.

- **check_use** : Vérifie si l'utilisation d'une place peut créer un conflit, particulièrement pour les types non copiables.

Ces fonctions sont appliquées aux différentes instructions du programme :
- Pour les assignations de place (**RVplace**)
- Pour les opérations unaires et binaires
- Pour la création de structures
- Pour la création d'emprunts
- Pour les appels de fonction
- Pour les conditions et les retours

Cette vérification complète assure qu'aucune opération n'entre en conflit avec les emprunts actifs, prévenant ainsi les conditions de course et autres problèmes de concurrence.

## Conclusion et défis

Ce projet m'a permis de mieux comprendre le concept qui me semblait obscur, qui est les lifetime. Maintenant je peux écrire du code rust en sachant précisément ce que je suis en train de faire, au lieu d'écrire n'importe quoi après avoir essayé juste de corriger en suivant les instructions du compilateur.
Le plus grand défi pour moi dans ce projet, c'était la quantité de code fourni qu'on doit lire et comprendre, et aussi presque mémoriser.

