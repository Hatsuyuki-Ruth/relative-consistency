module

public import Erdos739.Transfer
public import Erdos739.Matching
public import Erdos739.Copying

@[expose] public section

/-!
# The two stages in the construction of Theorem 1

Each proposition below describes one forcing stage. The proof
of `Prepare` is in `Erdos739.PrepStage`. The proof of `Build` is in
`Erdos739.DirectConstruction`. Both stages use the generic quotient models of YesMetaZFC.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

/-- Lemma 2, with a concrete closed sentence for profiles and functional diamond. -/
def Prepare : Prop := ∀ M, ∀ r : Ready M, Stage r Prepared

/-- The direct order and the common ladder required for the second stage.
This version exposes the precise data supplied by the first stage and
does not assume the density of monochromatic edges. -/
def Build : Prop :=
  ∀ M, ∀ r : Ready M, ∀ ω θ L E Z H : M.Domain,
    M.IsOmega ω → M.IsHartogsNumber (pairs r.zfc) θ ω →
    M.IsHartogsNumber (pairs r.zfc) L θ →
    (∀ n, M.mem n E ↔ M.mem n ω ∧ ∃ m, M.mem m ω ∧
      M.IsOrdinalAddition (pairs r.zfc) n m m) →
    Profiles (pairs r.zfc) Z L θ E → FunctionalDiamond (pairs r.zfc) H θ →
    ∃ B R z p T S : M.Domain,
      Cond_order_d M B R z ∧ M.mem p B ∧ p ≠ z ∧
      GraphOrder r.zfc B R z L θ T S ∧ Bookkeeping M B R z L θ ω T ∧
      (∀ J, Pairing (pairs r.zfc) θ J →
        BuildAlternatives (pairs r.zfc) B R z L θ T S Z H J) ∧
      ∀ G, G p → ∀ run : Run M B R z G,
        run.N.IsCardinal (pairs run.extZ) (run.j θ) ∧
        run.N.IsCardinal (pairs run.extZ) (run.j L) ∧
        run.N.SatisfiesSentence (gch_sentence_l kpair_convention_l)

theorem graphForcing_of_build (build : Build) (M) (r : Ready M)
    (prepared : Prepared M) : GraphForcing r.zfc := by
  obtain ⟨ω, θ, L, E, Z, H, hw, ht, hl, even, profiles, diamond⟩ :=
    (prepared_iff r.zfc).mp prepared
  obtain ⟨B, R, z, p, T, S, order, pb, pn, graph, book, alts, pres⟩ :=
    build M r ω θ L E Z H hw ht hl even profiles diamond
  have dense := hitDensity_of_alternatives (ZFC.models_zf_l r.zfc) order hw ht
    (fun n hn => ((even n).mp hn).1) profiles diamond alts
  exact ⟨ω, θ, L, B, R, z, p, T, S, hw, ht, hl, order, pb, pn, graph, book, dense, pres⟩

theorem theoremOneConsistency (prepare : Prepare) (build : Build) : TheoremOneConsistency :=
  theoremOneConsistency_of_construction prepare (graphForcing_of_build build)

theorem relativeConsistency (prepare : Prepare) (build : Build) : RelativeConsistency :=
  relativeConsistency_of_construction prepare (graphForcing_of_build build)

end Erdos739.Forcing
