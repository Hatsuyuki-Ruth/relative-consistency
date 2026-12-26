module

public import Erdos739.Consistency

@[expose] public section

/-! # The specific obstruction in Theorem 1 of *Chromatic gaps at double successors under GCH* -/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The fragment of Theorem 1 needed here. The Hartogs number of ω is ℵ₁.
No restriction on the size of the ambient graph or on triangles is needed. -/
set_predicate GapIn / gap_m[𝒞] () bound in M using I :=
  ⟪∃ ω κ V E, isOmega(ω) ∧ Hartogs_d(κ,ω) ∧ Graph(V,E) ∧ ¬ Colourable(V,E,κ) ∧
    ∀ W D, Subgraph(V,E,W,D) → Colourable(W,D,κ) → Colourable(W,D,ω)⟫

end

noncomputable def AlephOneGap : Sentence :=
  ⟨gap_m kpair_convention_l, gap_m_freeClosed kpair_convention_l⟩

/-- The graph and both palettes belong to the model. -/
theorem satisfies_gap_iff (Z : M.Models ZFC) :
    M.SatisfiesSentence AlephOneGap ↔
      ∃ ω κ V E, M.IsOmega ω ∧ M.IsHartogsNumber (pairs Z) κ ω ∧
        Graph (pairs Z) V E ∧ ¬ Colourable (pairs Z) V E κ ∧
        ∀ W D, Subgraph (pairs Z) V E W D →
          Colourable (pairs Z) W D κ → Colourable (pairs Z) W D ω := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨a⟩ := M.nonempty
  exact ⟨fun h => (gap_sat_l (pairs Z) Z.1 ⟨Fin.elim0, fun _ => a⟩).mp (h _),
    fun h f => (gap_sat_l (pairs Z) Z.1 ⟨Fin.elim0, f⟩).mpr h⟩

/-- A subgraph of chromatic cardinal ℵ₁ would be countably colourable.
Minimality would then inject the Hartogs number of ω into ω. -/
theorem gap_refutes_galvin (Z : M.Models ZFC) (hg : M.SatisfiesSentence AlephOneGap) :
    M.SatisfiesSentence NotGalvin := by
  obtain ⟨ω, κ, V, E, hw, hk, graph, large, lower⟩ := (satisfies_gap_iff Z).mp hg
  let zf := ZFC.models_zf_l Z
  let kp := ZF.modelsKP zf
  obtain ⟨f, hf⟩ := ZF.exists_identityBijection zf (pairs Z) ω
  have wk := (hk.2 ω (hw.isOrdinal kp)).mpr ⟨f, hf.1⟩
  have inf : M.IsInfiniteCardinal (pairs Z) ω κ :=
    ⟨hk.isCardinal zf (pairs Z), ZF.exists_inclusionInjection zf (pairs Z)
      (hk.1.transitive ω wk)⟩
  apply (satisfies_notGalvin_iff Z).mpr
  intro galvin
  have h := (galvinIn_iff Z).mpr ((satisfies_galvin_iff Z).mp galvin)
  obtain ⟨W, D, sub, col, least⟩ := h V E ω κ graph hw inf large
  exact hk.not_cardinalLessOrEqual kp (least ω (lower W D sub col))

noncomputable def GapTheory : SetTheory.Theory := fun s => Base s ∨ s = AlephOneGap

/-- The stronger consistency statement proved by the forcing construction. -/
def GapConsistency : Prop := Consistent ZFC → Consistent GapTheory

theorem relativeConsistency_of_gap (gap : GapConsistency) : RelativeConsistency := by
  intro h
  obtain ⟨M, hm, _⟩ := countable_model (Or.inl (Or.inl (.zf .extensionality))) (gap h)
  have Z : M.Models ZFC := ⟨hm.1, fun s hs => hm.2 s (Or.inl (Or.inl hs))⟩
  refine FirstOrderSemantics.consistent_l (M := M) ⟨hm.1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact hm.2 s (Or.inl hs)
  · exact gap_refutes_galvin Z (hm.2 _ (Or.inr rfl))

end Erdos739
