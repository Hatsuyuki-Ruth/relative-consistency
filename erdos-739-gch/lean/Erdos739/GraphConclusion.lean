module

public import Erdos739.Bounded

@[expose] public section

/-! # The graph conclusion of Theorem 1 as a closed sentence -/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The two Hartogs numbers are computed in the final model. -/
set_predicate TheoremOneIn / theoremOne_m[𝒞] () bound in M using I :=
  ⟪∃ ω θ L E, isOmega(ω) ∧ Hartogs_d(θ,ω) ∧ Hartogs_d(L,θ) ∧ Graph(L,E) ∧
    TriangleFree(E) ∧ LadderShape(L,E,θ) ∧ ChromaticEq(L,E,L) ∧
    ∀ W D, Subgraph(L,E,W,D) → Colourable(W,D,θ) → Colourable(W,D,ω)⟫

end

/-- The graph assertion alone. Preservation is a claim about the forcing. -/
noncomputable def TheoremOneGraph : Sentence :=
  ⟨theoremOne_m kpair_convention_l, theoremOne_m_freeClosed kpair_convention_l⟩

theorem satisfies_theoremOne_iff (Z : M.Models ZFC) :
    M.SatisfiesSentence TheoremOneGraph ↔ TheoremOneIn (pairs Z) := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨a⟩ := M.nonempty
  exact ⟨fun h => (theoremOne_sat_l (pairs Z) Z.1 ⟨Fin.elim0, fun _ => a⟩).mp (h _),
    fun h f => (theoremOne_sat_l (pairs Z) Z.1 ⟨Fin.elim0, f⟩).mpr h⟩

theorem theoremOne_of_maps (Z : M.Models ZFC) {ω θ L E : M.Domain}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber (pairs Z) θ ω)
    (hl : M.IsHartogsNumber (pairs Z) L θ) (graph : Graph (pairs Z) L E)
    (tri : TriangleFree (pairs Z) E) (shape : LadderShape (pairs Z) L E θ)
    (hit : Hits (pairs Z) L E θ) (cols : Columns (pairs Z) L E θ ω) :
    M.SatisfiesSentence TheoremOneGraph := by
  let zf := ZFC.models_zf_l Z
  have eq := (hits_iff_chromatic_eq Z graph hl).mp hit
  have wt := mem_hartogs zf (hw.isOrdinal (ZF.modelsKP zf)) ht
  exact (satisfies_theoremOne_iff Z).mpr ⟨ω, θ, L, E, hw, ht, hl, graph, tri, shape,
    (chromatic_eq_iff Z graph (hl.isCardinal zf (pairs Z))).mp eq,
    (columns_iff zf graph wt).mp cols⟩

theorem theoremOne_of_ladders (Z : M.Models ZFC) {ω θ L A P : M.Domain}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber (pairs Z) θ ω)
    (hl : M.IsHartogsNumber (pairs Z) L θ) (data : LadderData (pairs Z) L A P θ)
    (hit : Hits (pairs Z) L A θ) (cols : Columns (pairs Z) L A θ ω) :
    M.SatisfiesSentence TheoremOneGraph := by
  let zf := ZFC.models_zf_l Z
  obtain ⟨E, graph, sym⟩ := Labelled.symmetrize zf hl.1 data.1
  exact theoremOne_of_maps Z hw ht hl graph (data.triangleFree zf hl.1 sym)
    (data.shape zf hl.1 sym) (sym.hits hit) (sym.columns cols)

theorem gap_of_theoremOne (Z : M.Models ZFC) (h : M.SatisfiesSentence TheoremOneGraph) :
    M.SatisfiesSentence AlephOneGap := by
  obtain ⟨ω, θ, L, E, hw, ht, hl, graph, _, _, χ, lower⟩ := (satisfies_theoremOne_iff Z).mp h
  refine (satisfies_gap_iff Z).mpr ⟨ω, θ, L, E, hw, ht, graph, fun col => ?_, lower⟩
  exact Structure.IsHartogsNumber.not_cardinalLessOrEqual (ZF.modelsKP (ZFC.models_zf_l Z)) hl (χ.2 θ col)

end Erdos739
