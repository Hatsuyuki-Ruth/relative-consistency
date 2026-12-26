module

public import Erdos739.Columns

@[expose] public section

/-!
# The two chromatic requirements at a double successor

Here θ is the Hartogs number of μ. We use L for the paper's vertex set λ,
the Hartogs number of θ.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {V E W D θ μ L : M.Domain}

/-- An ordinal embeds into itself, so it is below its Hartogs number. -/
theorem mem_hartogs (Z : M.Models ZF) (o : M.IsOrdinal μ)
    (h : M.IsHartogsNumber I θ μ) : M.mem μ θ :=
  (h.2 μ o).mpr (ZF.exists_inclusionInjection Z I (fun _ => id))

/-- Below a successor cardinal the old palette already works. -/
theorem colourable_or_chromatic_eq (Z : M.Models ZFC) (graph : Graph I V E)
    (ht : M.IsHartogsNumber I θ μ) (col : Colourable I V E θ) :
    Colourable I V E μ ∨ ChromaticEq I V E θ := by
  let zf := ZFC.models_zf_l Z
  obtain ⟨hχ, hcol, least⟩ := chromatic_spec Z graph
  have card := ht.isCardinal zf I
  rcases hχ.eq_or_mem_of_cardinalLessOrEqual zf I card (least θ col) with eq | lt
  · exact Or.inr ((chromatic_eq_iff Z graph card).mp eq)
  · exact Or.inl (hcol.mono zf ((ht.2 _ hχ.1).mp lt))

/-- For a graph on θ⁺ vertices, hitting every θ-valued map is equivalent to
having chromatic number θ⁺. -/
theorem hits_iff_chromatic_eq (Z : M.Models ZFC) (graph : Graph I L E)
    (hl : M.IsHartogsNumber I L θ) :
    Hits I L E θ ↔ chromatic Z graph = L := by
  let zf := ZFC.models_zf_l Z
  rw [hits_iff, chromatic_eq_iff Z graph (hl.isCardinal zf I)]
  exact ⟨fun no => (colourable_or_chromatic_eq Z graph hl
    (graph.colourable_self zf)).resolve_left no,
    fun h col => hl.not_cardinalLessOrEqual (ZF.modelsKP zf) (h.2 θ col)⟩

/-- For θ = μ⁺, reducing every θ-colourable subgraph to μ colours is equivalent to omitting θ. -/
theorem columns_iff_omit (Z : M.Models ZFC) (graph : Graph I V E)
    (om : M.IsOrdinal μ) (ht : M.IsHartogsNumber I θ μ) :
    Columns I V E θ μ ↔
      ∀ W D, ∀ sub : Subgraph I V E W D, chromatic Z sub.2.2 ≠ θ := by
  let zf := ZFC.models_zf_l Z
  have card := ht.isCardinal zf I
  rw [columns_iff zf graph (mem_hartogs zf om ht)]
  constructor
  · intro lower W D sub eq
    have h := (chromatic_eq_iff Z sub.2.2 card).mp eq
    exact ht.not_cardinalLessOrEqual (ZF.modelsKP zf) (h.2 μ (lower W D sub h.1))
  · intro omitθ W D sub col
    exact (colourable_or_chromatic_eq Z sub.2.2 ht col).resolve_right fun he =>
      omitθ W D sub ((chromatic_eq_iff Z sub.2.2 card).mpr he)

/-- An exact equivalence for the two chromatic conclusions of Theorems 1 and 8.
No regularity of μ is required. -/
theorem double_successor_iff (Z : M.Models ZFC) (graph : Graph I L E)
    (om : M.IsOrdinal μ) (ht : M.IsHartogsNumber I θ μ) (hl : M.IsHartogsNumber I L θ) :
    Hits I L E θ ∧ Columns I L E θ μ ↔
      chromatic Z graph = L ∧
        ∀ W D, ∀ sub : Subgraph I L E W D, chromatic Z sub.2.2 ≠ θ :=
  and_congr (hits_iff_chromatic_eq Z graph hl) (columns_iff_omit Z graph om ht)

/-- Subgraphs of size at most θ are μ-colourable by the column argument alone. -/
theorem Columns.small (Z : M.Models ZF) (columns : Columns I V E θ μ)
    {k} (hk : M.mem k θ) (sub : Subgraph I V E W D)
    (small : M.CardinalLessOrEqual I W θ) : Colourable I W D μ :=
  columns.lower Z hk sub ((sub.2.2.colourable_self Z).mono Z small)

/-- Apply the paper's two requirements to the specific closed gap sentence. -/
theorem gap_of_columns (Z : M.Models ZFC) {ω}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber (pairs Z) θ ω)
    (graph : Graph (pairs Z) V E) (hits : Hits (pairs Z) V E θ)
    (columns : Columns (pairs Z) V E θ ω) : M.SatisfiesSentence AlephOneGap := by
  let zf := ZFC.models_zf_l Z
  have wk := mem_hartogs zf (hw.isOrdinal (ZF.modelsKP zf)) ht
  exact (satisfies_gap_iff Z).mpr ⟨ω, θ, V, E, hw, ht, graph, hits_iff.mp hits,
    (columns_iff zf graph wk).mp columns⟩

end Erdos739
