module

public import Erdos739.Greedy

@[expose] public section

/-!
# Corollary 7

A separate bound is permitted at each vertex. We only require containment
in a bounded initial segment of the ladder, so further deletions are allowed.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

/-- Nonempty earlier neighbourhoods in D are bounded below their vertex. -/
set_predicate BoundedEarlier / boundedEarlier_m[𝒞] (L D) in M using I :=
  ⟪∀ y ∈ L, (∃ x ∈ y, pairIn(x,y,D)) →
    ∃ b ∈ y, ∀ x ∈ y, pairIn(x,y,D) → x ∈ b ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)⟫

end

variable {I : 𝒞.Interpretation M} {L W D E θ μ s y b B : M.Domain}

/-- A bounded part of an increasing cofinal sequence embeds into an index
strictly below its length. Use the inverse enumeration on B. -/
theorem bounded_ladder_embeds (Z : M.Models ZF)
    (cof : M.IsCofinalOrdinalSequence I s θ y) (by' : M.mem b y)
    (subset : ∀ x, M.mem x B → (∃ j, M.PairMember I j x s) ∧ (M.mem x b ∨ x = b)) :
    ∃ i, M.mem i θ ∧ M.CardinalLessOrEqual I B i := by
  obtain ⟨R, range, union⟩ := cof.isLimit.2.2
  obtain ⟨v, vr, bv⟩ := (union b).mp by'
  obtain ⟨i, iv⟩ := (range v).mp vr
  have seq := cof.isIncreasing.1.1
  have inc := cof.isIncreasing.2
  have idx {j x} (jx : M.PairMember I j x s) := (seq.2.2 j).mpr ⟨x, jx⟩
  have it := idx iv
  have ov := cof.isIncreasing.1.2 i it v iv
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
  obtainₛ r, fn, read := ⟪x ∈ B ↦ j ∈ i | pairIn(j,x,s)⟫ using I
  case unique =>
    intro x _ j k jx kx
    rcases seq.1.compare_eq_l Z.1 (idx jx) (idx kx) with e | jk | kj
    · exact e
    · exact (irr x (inc j (idx jx) k (idx kx) jk x x jx kx)).elim
    · exact (irr x (inc k (idx kx) j (idx jx) kj x x kx jx)).elim
  case bound =>
    intro x j hx jx
    have xv : M.mem x v := ((subset x hx).2).elim (ov.transitive b bv x) (fun e => e.symm ▸ bv)
    rcases seq.1.compare_eq_l Z.1 (idx jx) it with e | ji | ij
    · subst j
      have eq := seq.2.1.2 i x v jx iv
      exact (irr v (eq ▸ xv)).elim
    · exact ji
    · have vx := inc i it j (idx jx) ij v x iv jx
      exact (irr v (ov.transitive x xv v vx)).elim
  refine ⟨i, it, r, fn, fun x z j xj zj => ?_⟩
  exact seq.2.1.2 j x z ((read x j).mp xj).2 ((read z j).mp zj).2

theorem LadderShape.smallEarlier (Z : M.Models ZF) (shape : LadderShape I L E θ)
    {k} (hk : M.mem k θ) (sub : Subgraph I L E W D) (bounded : BoundedEarlier I L D) :
    SmallEarlier I L D θ := by
  intro v vl
  obtainₛ A, row := ⟪x ∈ v | pairIn(x,v,D)⟫ using I
  refine ⟨A, row, ?_⟩
  by_cases h : ∃ x, M.mem x v ∧ M.PairMember I x v D
  · have adj := ((subgraph_iff I L E W D).mp sub).2.2
    obtain ⟨bound, bv, cut⟩ := bounded v vl h
    obtain ⟨t, tv, edge⟩ := h
    obtain ⟨f, cof, range⟩ := shape v vl ⟨t, tv, adj t v edge⟩
    apply bounded_ladder_embeds Z cof bv
    intro x hx
    obtain ⟨xv, xvD⟩ := (row x).mp hx
    exact ⟨(range x).mp ⟨xv, adj x v xvD⟩, cut x xv xvD⟩
  · exact ⟨k, hk, ZF.exists_inclusionInjection Z I
      (fun x hx => (h ⟨x, (row x).mp hx⟩).elim)⟩

/-- Corollary 7 in the general form with θ = μ⁺. Theorem 1 takes μ = ω. -/
theorem bounded_colourable (Z : M.Models ZF) (o : M.IsOrdinal L) (om : M.IsOrdinal μ)
    (ht : M.IsHartogsNumber I θ μ) (shape : LadderShape I L E θ)
    (cols : Columns I L E θ μ) (sub : Subgraph I L E W D) (bounded : BoundedEarlier I L D) :
    Colourable I W D μ := by
  have mt := mem_hartogs Z om ht
  have small := shape.smallEarlier Z mt sub bounded
  exact cols.lower Z mt sub
    (greedy_colourable Z o (ht.isCardinal Z I) small sub.2.2 sub.1)

/-- The statement in the paper, assuming only the indicated graph properties.
No particular forcing presentation is needed for this implication. -/
theorem corollary7 (Z : M.Models ZF) {ω : M.Domain}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber I θ ω) (hl : M.IsHartogsNumber I L θ)
    (shape : LadderShape I L E θ)
    (lower : ∀ W D, Subgraph I L E W D → Colourable I W D θ → Colourable I W D ω)
    (sub : Subgraph I L E W D) (bounded : BoundedEarlier I L D) :
    Colourable I W D ω := by
  have mt := mem_hartogs Z (hw.isOrdinal (ZF.modelsKP Z)) ht
  exact lower W D sub (greedy_colourable Z hl.1 (ht.isCardinal Z I)
    (shape.smallEarlier Z mt sub bounded) sub.2.2 sub.1)

end Erdos739
