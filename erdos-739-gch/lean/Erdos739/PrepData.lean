module

public import Erdos739.Profiles
public import Erdos739.GenericUnion
public import YesMetaZFC.SetTheory.Card.CountablePair
public import YesMetaZFC.SetTheory.Card.CountableUnion
public import YesMetaZFC.Model.Forcing.Closed.Basic

@[expose] public section

/-!
# Lemma 2. The two factors of the preparation

The profile table contains triples (a,j,c) for z_a(j) = c. The diamond
table contains (i,j,c) for w_i(j) = c. The separate lengths and support
are included in a condition even when no triples are present.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

set_predicate Triple / triple_m (p a j c) in M :=
  ⟪∃ v, kpair0_sat_l(p,a,v) ∧ kpair0_sat_l(v,j,c)⟫

set_predicate Cell / cell_m (F a j c) in M :=
  ⟪∃ p ∈ F, Triple(p,a,j,c)⟫

set_predicate Single / single_m (F) in M :=
  ⟪∀ a j c k, Cell(F,a,j,c) → Cell(F,a,j,k) → Formula.satisfies_extensionalEq_iff_eq(c,k)⟫

/-- Equality at a coordinate implies agreement at every preceding coordinate. -/
set_predicate Coherent / coherent_m (F) in M :=
  ⟪∀ a b j c, Cell(F,a,j,c) → Cell(F,b,j,c) →
    ∀ i ∈ j, ∀ k, Cell(F,a,i,k) → Cell(F,b,i,k)⟫

/-- R is a rectangular table whose rows can coincide. -/
set_predicate Rectangle / rectangle_m (d A F E) in M :=
  ⟪(∀ t ∈ F, ∃ a ∈ A, ∃ j ∈ d, ∃ c ∈ E, Triple(t,a,j,c)) ∧
    (∀ a ∈ A, ∀ j ∈ d, ∃ c, Cell(F,a,j,c)) ∧ Single(F) ∧ Coherent(F)⟫

/-- D is a triangular table, including the empty function at i = 0. -/
set_predicate Guesses / guesses_m (l D) in M :=
  ⟪(∀ t ∈ D, ∃ i ∈ l, ∃ j ∈ i, ∃ c ∈ i, Triple(t,i,j,c)) ∧
    (∀ i ∈ l, ∀ j ∈ i, ∃ c, Cell(D,i,j,c)) ∧ Single(D)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Legal / legal_m[𝒞] (ω θ L E d A F l D) in M using I :=
  ⟪d ∈ θ ∧ A ⊆ L ∧ embedsInto(A,ω) ∧ Rectangle(d,A,F,E) ∧ l ∈ θ ∧ Guesses(l,D)⟫

end

/-- The new coordinates separate the old support, even for two rows that
were identical. New indices are allowed to copy old rows. -/
set_predicate Separates / separates_m (d A h P) in M :=
  ⟪∀ a ∈ A, ∀ b ∈ A, ∀ j ∈ h, ¬ j ∈ d → ∀ c,
    Cell(P,a,j,c) → Cell(P,b,j,c) → Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

set_predicate Stronger / stronger_m (h X P n Q d A F l D) in M :=
  ⟪d ⊆ h ∧ A ⊆ X ∧ F ⊆ P ∧ l ⊆ n ∧ D ⊆ Q ∧ Separates(d,A,h,P)⟫

/-- External projections of one internal condition, for readable proofs. -/
structure State (M : Structure.{u}) where
  height : M.Domain
  support : M.Domain
  rows : M.Domain
  length : M.Domain
  guesses : M.Domain

namespace State

def Valid {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω θ L E : M.Domain)
    (p : State M) : Prop :=
  Legal I ω θ L E p.height p.support p.rows p.length p.guesses

def Extends (q p : State M) : Prop :=
  Stronger q.height q.support q.rows q.length q.guesses p.height p.support p.rows p.length p.guesses

end State

variable {p q r : State M} {a b i j k c d l A F P D E t : M.Domain}

theorem Triple.unique (h : Triple t a j c) (h' : Triple t b i k) :
    a = b ∧ j = i ∧ c = k := by
  obtain ⟨_, p₁, v₁⟩ := h
  obtain ⟨_, p₂, v₂⟩ := h'
  obtain ⟨ab, rfl⟩ := kpair_injective_l M p₁ p₂
  exact ⟨ab, kpair_injective_l M v₁ v₂⟩

theorem Triple.exists (Z : M.Models ZF) (a j c : M.Domain) : ∃ t, Triple t a j c := by
  let I := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP Z))
  obtain ⟨v, hv⟩ := I.total j c
  obtain ⟨t, ht⟩ := I.total a v
  exact ⟨t, v, ht, hv⟩

theorem Triple.eq (e : Extensional M) {s} (h : Triple t a j c) (h' : Triple s a j c) : t = s := by
  obtain ⟨_, ht, hv⟩ := h
  obtain ⟨_, hs, hw⟩ := h'
  exact kpair_unique_l M e ht ((kpair_unique_l M e hw hv) ▸ hs)

theorem Cell.mono (h : Cell F a j c) (sub : M.MemberSubset F P) : Cell P a j c := by
  obtain ⟨x, hx, code⟩ := h
  exact ⟨x, sub x hx, code⟩

theorem Rectangle.bounds (rect : Rectangle d A F E) (cell : Cell F a j c) :
    M.mem a A ∧ M.mem j d ∧ M.mem c E := by
  obtain ⟨x, hx, code⟩ := cell
  obtain ⟨_, ha, _, hj, _, hc, code'⟩ := rect.1 x hx
  obtain ⟨rfl, rfl, rfl⟩ := Triple.unique code code'
  exact ⟨ha, hj, hc⟩

theorem Guesses.bounds (guesses : Guesses l D) (cell : Cell D i j c) :
    M.mem i l ∧ M.mem j i ∧ M.mem c i := by
  obtain ⟨x, hx, code⟩ := cell
  obtain ⟨_, hi, _, hj, _, hc, code'⟩ := guesses.1 x hx
  obtain ⟨rfl, rfl, rfl⟩ := Triple.unique code code'
  exact ⟨hi, hj, hc⟩

namespace State
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {ω θ L : M.Domain}

theorem Valid.rect (h : p.Valid I ω θ L E) : Rectangle p.height p.support p.rows E := h.2.2.2.1
theorem Valid.tri (h : p.Valid I ω θ L E) : Guesses p.length p.guesses := h.2.2.2.2.2
theorem Valid.len (h : p.Valid I ω θ L E) : M.mem p.length θ := h.2.2.2.2.1

theorem Extends.refl (p : State M) : p.Extends p :=
  ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id,
    fun _ _ _ _ _ hj hn => (hn hj).elim⟩

theorem Extends.row (h : q.Extends p) (x : Cell p.rows a j c) : Cell q.rows a j c :=
  x.mono h.2.2.1

theorem Extends.guess (h : q.Extends p) (x : Cell p.guesses a j c) : Cell q.guesses a j c :=
  x.mono h.2.2.2.2.1

/-- An entry at an old address in a larger table is the original entry. -/
theorem Extends.old (h : q.Extends p) (hp : p.Valid I ω θ L E) (hq : q.Valid I ω θ L E)
    (ha : M.mem a p.support) (hj : M.mem j p.height) (hc : Cell q.rows a j c) :
    Cell p.rows a j c := by
  obtain ⟨v, hv⟩ := hp.rect.2.1 a ha j hj
  exact (hq.rect.2.2.1 a j v c (h.row hv) hc) ▸ hv

/-- The intermediate height determines which separation clause to use. -/
theorem Extends.trans (rq : r.Extends q) (qp : q.Extends p)
    (hq : q.Valid I ω θ L E) (hr : r.Valid I ω θ L E) : r.Extends p := by
  refine ⟨fun x hx => rq.1 x (qp.1 x hx), fun x hx => rq.2.1 x (qp.2.1 x hx),
    fun x hx => rq.2.2.1 x (qp.2.2.1 x hx),
    fun x hx => rq.2.2.2.1 x (qp.2.2.2.1 x hx),
    fun x hx => rq.2.2.2.2.1 x (qp.2.2.2.2.1 x hx), ?_⟩
  intro x hx y hy v vr vp w xw yw
  have xq := qp.2.1 x hx
  have yq := qp.2.1 y hy
  by_cases vq : M.mem v q.height
  · exact qp.2.2.2.2.2 x hx y hy v vq vp w
      (rq.old hq hr xq vq xw) (rq.old hq hr yq vq yw)
  · exact rq.2.2.2.2.2 x xq y yq v vr vq w xw yw

end State
end Erdos739.Prep
