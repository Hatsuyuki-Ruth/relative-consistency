module

/-!
# Erdős 739 under GCH

We state relative consistency in terms of first-order models. If ZFC has a
model, then ZFC + GCH has a model containing a graph G and an infinite
cardinal κ below χ(G) such that no subgraph of G has chromatic number κ.
A subgraph may omit both vertices and edges.

The domain is an arbitrary nonempty type with a binary membership relation.
There is no assumption of transitivity, external well-foundedness or standard
natural numbers. All sets, functions, palettes and colourings are internal.
Only the quantification over finite formulas in the two ZFC schemes is external.
-/

@[expose] public section
namespace Erdos739.Palomar

/-- A membership structure in the smallest universe of types. -/
structure World where
  D : Type
  nonempty : Nonempty D
  mem : D → D → Prop

/-- Formulas with n available variables, numbered from the innermost binder.
Equality by extensionality and inclusion are abbreviations in the membership language. -/
inductive Form : Nat → Type
  | bot {n} : Form n
  | top {n} : Form n
  | mem {n} (i j : Fin n) : Form n
  | same {n} (i j : Fin n) : Form n
  | sub {n} (i j : Fin n) : Form n
  | neg {n} (p : Form n) : Form n
  | conj {n} (p q : Form n) : Form n
  | disj {n} (p q : Form n) : Form n
  | imp {n} (p q : Form n) : Form n
  | iff {n} (p q : Form n) : Form n
  | all {n} (p : Form (n+1)) : Form n
  | ex {n} (p : Form (n+1)) : Form n

/-- Assign the new object to variable zero and shift the old assignment. -/
def push {D : Type} {n : Nat} (x : D) (a : Fin n → D) : Fin (n+1) → D
  | ⟨0, _⟩ => x
  | ⟨k+1, h⟩ => a ⟨k, Nat.lt_of_succ_lt_succ h⟩

namespace World
variable (M : World)

/-- By extensionality, two sets are equal iff they have the same members. -/
def Same (x y : M.D) : Prop := ∀ z, M.mem z x ↔ M.mem z y

/-- Every member of x belongs to y. -/
def Sub (x y : M.D) : Prop := ∀ z, M.mem z x → M.mem z y

/-- First-order satisfaction with a finite assignment of parameters. -/
def Holds {n : Nat} (p : Form n) (a : Fin n → M.D) : Prop :=
  match p with
  | .bot => False
  | .top => True
  | .mem i j => M.mem (a i) (a j)
  | .same i j => M.Same (a i) (a j)
  | .sub i j => M.Sub (a i) (a j)
  | .neg p => ¬ Holds p a
  | .conj p q => Holds p a ∧ Holds q a
  | .disj p q => Holds p a ∨ Holds q a
  | .imp p q => Holds p a → Holds q a
  | .iff p q => Holds p a ↔ Holds q a
  | .all p => ∀ x, Holds p (push x a)
  | .ex p => ∃ x, Holds p (push x a)

/-- An inductive set contains the empty set and is closed under successor. -/
def InductiveSet (w : M.D) : Prop :=
  (∃ e, (∀ x, ¬ M.mem x e) ∧ M.mem e w) ∧
    ∀ x, M.mem x w → ∃ s, (∀ y, M.mem y s ↔ M.mem y x ∨ M.Same y x) ∧ M.mem s w

/-- P contains exactly the internal subsets of x. -/
def Power (P x : M.D) : Prop := ∀ y, M.mem y P ↔ M.Sub y x

/-- Choice in the form of a transversal for each disjoint family of nonempty sets. -/
def Choice : Prop :=
  ∀ A, ((∀ x, M.mem x A → ∃ y, M.mem y x) ∧
    (∀ x, M.mem x A → ∀ y, M.mem y A → x ≠ y → ¬ ∃ z, M.mem z x ∧ M.mem z y)) →
    ∃ C, ∀ x, M.mem x A → ∃ y, (M.mem y C ∧ M.mem y x) ∧
      ∀ z, (M.mem z C ∧ M.mem z x) → z = y

/-- ZFC with full separation and collection. All finite parameter lists are allowed.
For collection the output occupies slot zero and the input occupies slot one. -/
structure IsZFC : Prop where
  ext : ∀ x y, M.Same x y → x = y
  empty : ∃ e, ∀ x, ¬ M.mem x e
  pairing : ∀ x y, ∃ p, ∀ z, M.mem z p ↔ M.Same z x ∨ M.Same z y
  union : ∀ A, ∃ u, ∀ x, M.mem x u ↔ ∃ s, M.mem s A ∧ M.mem x s
  power : ∀ x, ∃ P, M.Power P x
  infinity : ∃ w, M.InductiveSet w
  foundation : ∀ x, (∃ z, M.mem z x) →
    ∃ y, M.mem y x ∧ ∀ z, M.mem z x → ¬ M.mem z y
  separation : ∀ {n} (p : Form (n+1)) (a : Fin n → M.D) A,
    ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ M.Holds p (push x a)
  collection : ∀ {n} (p : Form (n+2)) (a : Fin n → M.D) A,
    (∀ x, M.mem x A → ∃ y, M.Holds p (push y (push x a))) →
    ∃ B, ∀ x, M.mem x A → ∃ y, M.mem y B ∧ M.Holds p (push y (push x a))
  choice : M.Choice

/-- The unordered pair {x, y}. -/
def Pair (p x y : M.D) : Prop := ∀ z, M.mem z p ↔ z = x ∨ z = y

/-- The Kuratowski pair {{x}, {x, y}}. -/
def Ordered (p x y : M.D) : Prop :=
  ∃ s t, (∀ z, M.mem z s ↔ z = x) ∧ M.Pair t x y ∧ M.Pair p s t

/-- The ordered pair (x, y) belongs to R. -/
def At (R x y : M.D) : Prop := ∃ p, M.Ordered p x y ∧ M.mem p R

/-- A set of ordered pairs, without any other elements. -/
def Relation (R : M.D) : Prop := ∀ p, M.mem p R → ∃ x y, M.Ordered p x y

/-- A single-valued relation with domain A and values in B. -/
def Map (f A B : M.D) : Prop :=
  (M.Relation f ∧ ∀ x y z, M.At f x y → M.At f x z → y = z) ∧
  (∀ x, M.mem x A ↔ ∃ y, M.At f x y) ∧
  (∀ x, M.mem x A → ∃ y, M.mem y B ∧ M.At f x y)

/-- An internal injection from A to B. -/
def Injection (f A B : M.D) : Prop :=
  M.Map f A B ∧ ∀ x y z, M.At f x z → M.At f y z → x = y

/-- Cardinal comparison by an internal injection. -/
def Embeds (A B : M.D) : Prop := ∃ f, M.Injection f A B

/-- Equality of cardinalities by an internal bijection. -/
def Equinumerous (A B : M.D) : Prop :=
  ∃ f, M.Injection f A B ∧ ∀ y, M.mem y B → ∃ x, M.mem x A ∧ M.At f x y

/-- A transitive set well-ordered by membership. The least-element clause
quantifies over subsets belonging to the structure. -/
def Ordinal (o : M.D) : Prop :=
  (∀ y, M.mem y o → ∀ x, M.mem x y → M.mem x o) ∧
  (∀ x, M.mem x o → ¬ M.mem x x) ∧
  (∀ x, M.mem x o → ∀ y, M.mem y o → ∀ z, M.mem z o →
    M.mem x y → M.mem y z → M.mem x z) ∧
  (∀ x, M.mem x o → ∀ y, M.mem y o → M.Same x y ∨ M.mem x y ∨ M.mem y x) ∧
  (∀ s, M.Sub s o → (∃ x, M.mem x s) →
    ∃ x, M.mem x s ∧ ∀ y, M.mem y s → M.Same x y ∨ M.mem x y)

/-- The least inductive set. -/
def Omega (w : M.D) : Prop :=
  M.InductiveSet w ∧ ∀ x, M.InductiveSet x → M.Sub w x

/-- An initial ordinal admitting an injection from ω. -/
def InfiniteCardinal (w k : M.D) : Prop :=
  (M.Ordinal k ∧ ∀ a, M.mem a k → ¬ M.Equinumerous a k) ∧ M.Embeds w k

/-- The ordinals below h are precisely those that inject into x. -/
def Hartogs (h x : M.D) : Prop :=
  M.Ordinal h ∧ ∀ a, M.Ordinal a → (M.mem a h ↔ M.Embeds a x)

/-- For every infinite cardinal k, its power set has cardinality k⁺,
the Hartogs number of k. -/
def GCH : Prop :=
  ∀ w k P h, M.Omega w → M.InfiniteCardinal w k → M.Power P k →
    M.Hartogs h k → M.Equinumerous P h

/-- A simple undirected graph with vertex set V and edge relation E. -/
def Graph (V E : M.D) : Prop :=
  M.Relation E ∧ (∀ x y, M.At E x y → M.mem x V ∧ M.mem y V) ∧
    (∀ x, ¬ M.At E x x) ∧ ∀ x y, M.At E x y → M.At E y x

/-- A subgraph can omit both vertices and edges. -/
def Subgraph (V E W D : M.D) : Prop := M.Sub W V ∧ M.Sub D E ∧ M.Graph W D

/-- A proper colouring of the vertices from a palette C. -/
def Colourable (V E C : M.D) : Prop :=
  ∃ f, M.Map f V C ∧ ∀ x y c, M.At E x y → M.At f x c → ¬ M.At f y c

/-- The graph admits a colouring from k, and k embeds into every such palette. -/
def ChromaticEq (V E k : M.D) : Prop :=
  M.Colourable V E k ∧ ∀ C, M.Colourable V E C → M.Embeds k C

/-- Every infinite cardinal κ below χ(G) is the chromatic number of
some subgraph. We express κ < χ(G) by saying that G has no proper κ-colouring. -/
def Galvin : Prop :=
  ∀ V E w k, M.Graph V E → M.Omega w → M.InfiniteCardinal w k →
    ¬ M.Colourable V E k → ∃ W D, M.Subgraph V E W D ∧ M.ChromaticEq W D k

end World

/-- If ZFC has a model, it has a model satisfying GCH in which Galvin's assertion fails. -/
theorem relativeConsistency :
    (∃ M : World, M.IsZFC) → ∃ M : World, M.IsZFC ∧ M.GCH ∧ ¬ M.Galvin := by
  sorry

end Erdos739.Palomar
