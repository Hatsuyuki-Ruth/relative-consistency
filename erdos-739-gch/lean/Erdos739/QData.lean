module

public import Erdos739.PrepStage

@[expose] public section

/-!
# Section 3. The assignments in Q

A, P and D contain the pairs (x,y) for x ∈ L_y, (y,p(y)) and (x,η)
for x ∈ x_η, respectively. A missing ladder at a point of cofinality θ
is a mark. Missing rows at other points are blanks. Length is part of
the condition, so both sorts of negative information survive extension.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Row / row_m[𝒞] (A y U) in M using I :=
  ⟪(∃ x, pairIn(x,y,A)) ∧ ∀ x, x ∈ U ↔ pairIn(x,y,A)⟫

set_predicate Test / test_m[𝒞] (A D y U) in M using I :=
  ⟪Row(A,y,U) ∨ Row(D,y,U)⟫

/-- Rule (b), including equality of the whole prefix at each proper
accumulation point. The witness of accumulation guarantees nonemptiness. -/
set_predicate Prefixes / prefixes_m[𝒞] (D y U) in M using I :=
  ⟪∀ η ∈ y, Oc_acc_d(U,η) → ∀ x, pairIn(x,η,D) ↔ x ∈ U ∧ x ∈ η⟫

/-- Each nonempty row is enumerated in increasing order with no repetitions.
The witnesses are internal sets but are not extra coordinates of a condition. -/
set_predicate Sequence / sequence_m[𝒞] (A y κ P D) in M using I :=
  ⟪∃ U f, (∀ x, x ∈ U ↔ pairIn(x,y,A)) ∧ cofinalSequence(f,κ,y) ∧
    isRange(U,f) ∧ Spaced(P,U) ∧ Prefixes(D,y,U)⟫

set_predicate Tops / tops_m[𝒞] (θ ρ A P D) in M using I :=
  ⟪relationSet(A) ∧ Labelled(ρ,A,P) ∧ Formula.satisfies_isFunction_iff(P) ∧
    (∀ y b, pairIn(y,b,P) → ∃ x, pairIn(x,y,A)) ∧
    ∀ y, (∃ x, pairIn(x,y,A)) → isCof(θ,y) ∧ Sequence(A,y,θ,P,D)⟫

/-- Indices below θ are precisely the countable ordinals. Cofinal sequences
in this library automatically have nonzero limit length. -/
set_predicate Records / records_m[𝒞] (ω θ ρ P D) in M using I :=
  ⟪relationSet(D) ∧ ∀ η, (∃ x, pairIn(x,η,D)) →
    η ∈ ρ ∧ isCof(ω,η) ∧ ∃ κ ∈ θ, Sequence(D,η,κ,P,D)⟫

set_predicate Marks / marks_m[𝒞] (θ ρ A D) in M using I :=
  ⟪∀ δ ∈ ρ, isCof(θ,δ) → (¬ ∃ x, pairIn(x,δ,A)) →
    ∃ C, Oc_club_d(δ,C) ∧ ∀ η ∈ C, ¬ ∃ x, pairIn(x,η,D)⟫

set_predicate Legal / legal_m[𝒞] (ω θ L ρ A P D) in M using I :=
  ⟪ρ ∈ L ∧ (∃ γ, Formula.satisfies_isSuccessor_iff(ρ,γ)) ∧ Tops(θ,ρ,A,P,D) ∧
    Records(ω,θ,ρ,P,D) ∧ Marks(θ,ρ,A,D)⟫

set_predicate Stronger / stronger_m[𝒞] (σ F S H ρ A P D) in M using I :=
  ⟪ρ ⊆ σ ∧ ∀ y ∈ ρ, (∀ x, pairIn(x,y,F) ↔ pairIn(x,y,A)) ∧
    (∀ b, pairIn(y,b,S) ↔ pairIn(y,b,P)) ∧ (∀ x, pairIn(x,y,H) ↔ pairIn(x,y,D))⟫

end

structure State (M : Structure.{u}) where
  length : M.Domain
  graph : M.Domain
  labels : M.Domain
  records : M.Domain

namespace State

def Valid {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω θ L : M.Domain)
    (p : State M) : Prop :=
  Legal I ω θ L p.length p.graph p.labels p.records

def Extends {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (q p : State M) : Prop :=
  Stronger I q.length q.graph q.labels q.records p.length p.graph p.labels p.records

end State

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}

theorem State.Extends.refl (I : 𝒞.Interpretation M) (p : State M) : Extends I p p :=
  ⟨fun _ h => h, fun _ _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩

theorem State.Extends.trans (h : Extends I r q) (k : Extends I q p) : Extends I r p :=
  ⟨fun x hx => h.1 x (k.1 x hx), fun y hy =>
    let a := h.2 y (k.1 y hy)
    let c := k.2 y hy
    ⟨fun x => (a.1 x).trans (c.1 x), fun b => (a.2.1 b).trans (c.2.1 b),
      fun x => (a.2.2 x).trans (c.2.2 x)⟩⟩

theorem State.Extends.tests (h : Extends I q p) (hy : M.mem y p.length) :
    Test I q.graph q.records y U ↔ Test I p.graph p.records y U := by
  have row {F A} (e : ∀ x, M.PairMember I x y F ↔ M.PairMember I x y A) :
      Row I F y U ↔ Row I A y U :=
    and_congr (exists_congr e) (forall_congr' fun x => iff_congr Iff.rfl (e x))
  exact or_congr (row (h.2 y hy).1) (row (h.2 y hy).2.2)

theorem Tops.ladders (h : Tops I θ ρ A P D) : LadderData I ρ A P θ := by
  refine ⟨h.2.1, fun y _ e => ?_⟩
  obtain ⟨U, f, read, cf, ran, sp, _⟩ := (h.2.2.2.2 y e).2
  exact ⟨U, f, read, sp, cf, ran⟩

theorem Tops.label (h : Tops I θ ρ A P D) (o : M.IsOrdinal ρ)
    (lab : M.PairMember I y b P) : M.mem y ρ ∧ M.mem b y := by
  obtain ⟨x, edge⟩ := h.2.2.2.1 y b lab
  obtain ⟨hy, xy, c, cx, yc⟩ := h.2.1 x y edge
  have eq := h.2.2.1.2 y b c lab yc
  exact ⟨hy, (o.mem hy).transitive x xy b (eq.symm ▸ cx)⟩

namespace State.Valid
variable (h : Valid I ω θ L p)
include h

theorem tops : Tops I θ p.length p.graph p.labels p.records := h.2.2.1
theorem recs : Records I ω θ p.length p.labels p.records := h.2.2.2.1
theorem marks : Marks I θ p.length p.graph p.records := h.2.2.2.2
theorem ladders : LadderData I p.length p.graph p.labels θ := h.tops.ladders

theorem test (Z : M.Models ZF) (u : Test I p.graph p.records y U) :
    M.mem y p.length ∧ M.IsCofinalSubset U y ∧ Spaced I p.labels U ∧ Prefixes I p.records y U := by
  have aux {F κ} (row : Row I F y U) (s : Sequence I F y κ p.labels p.records) :
      M.IsCofinalSubset U y ∧ Spaced I p.labels U ∧ Prefixes I p.records y U := by
    obtain ⟨V, f, read, cf, ran, sp, pref⟩ := s
    have eq := Z.1.eq_of_same_members U V fun x => (row.2 x).trans (read x).symm
    subst V
    exact ⟨cf.range_isCofinalSubset Z.1 ran, sp, pref⟩
  rcases u with top | recd
  · obtain ⟨x, xy⟩ := top.1
    exact ⟨(h.ladders.1 x y xy).1, aux top (h.tops.2.2.2.2 y top.1).2⟩
  · obtain ⟨hy, _, _, _, s⟩ := h.recs.2 y recd.1
    exact ⟨hy, aux recd s⟩

theorem independent (Z : M.Models ZF) (o : M.IsOrdinal L)
    (u : Test I p.graph p.records y U) (hx : M.mem x U) (ht : M.mem t U) :
    ¬ M.PairMember I x t p.graph :=
  (h.test Z u).2.2.1.independent Z (o.mem h.1) h.ladders.1 hx ht

end State.Valid

end Erdos739.Q
