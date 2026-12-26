module

public import Erdos739.Density

@[expose] public section

/-!
# The graph-producing stage of Theorem 1

Only the preservation of θ and L as cardinals is needed to identify the
palettes in the extension. The proof of the graph conclusion is independent
of the GCH calculation.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {B R z L θ ω T S : M.Domain} {G : M.Domain → Prop}

namespace Run
variable (r : Run M B R z G)

/-- A surviving successor cardinal is still the Hartogs number of the old
ordinal. All the injections for strictly smaller ordinals survive. -/
theorem hartogs {κ μ : M.Domain} (om : M.IsOrdinal μ)
    (succ : M.IsHartogsNumber (pairs r.zfc) κ μ)
    (card : r.N.IsCardinal (pairs r.extZ) (r.j κ)) :
    r.N.IsHartogsNumber (pairs r.extZ) (r.j κ) (r.j μ) := by
  let groundZF := ZFC.models_zf_l r.zfc
  let zf := ZFC.models_zf_l r.extZ
  have mk := r.mem.mpr (mem_hartogs groundZF om succ)
  have no := ZF.cardinal_not_le_member_l (pairs r.extZ) zf card mk
  refine ⟨card.1, fun a oa => ?_⟩
  constructor
  · intro ak
    obtain ⟨t, tk, rfl⟩ := (r.full κ a).mp ak
    obtain ⟨f, hf⟩ := (succ.2 t (succ.1.mem tk)).mp tk
    exact ⟨r.j f, image_injection_l (N := r.N) r.j r.inj r.full hf⟩
  · intro le
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) oa card.1 with eq | lt | gt
    · exact (no (eq ▸ le)).elim
    · exact lt
    · obtain ⟨g, hg⟩ := le
      obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection zf (pairs r.extZ) (oa.transitive _ gt)
      exact (no (ZF.exists_compositionInjection zf (pairs r.extZ) hf hg)).elim

/-- The quantifiers range over all functions and subgraphs in the same
extension, including new ones. -/
theorem theoremOne (hw : M.IsOmega ω) (ht : M.IsHartogsNumber (pairs r.zfc) θ ω)
    (hl : M.IsHartogsNumber (pairs r.zfc) L θ)
    (graph : GraphOrder r.zfc B R z L θ T S)
    (book : Bookkeeping M B R z L θ ω T) (dense : HitDensity M B R z L θ T)
    (thetaCard : r.N.IsCardinal (pairs r.extZ) (r.j θ))
    (lambdaCard : r.N.IsCardinal (pairs r.extZ) (r.j L)) :
    r.N.SatisfiesSentence TheoremOneGraph := by
  let zf := ZFC.models_zf_l r.zfc
  have ow := hw.isOrdinal (ZF.modelsKP zf)
  have wt := mem_hartogs zf ow ht
  have tl := mem_hartogs zf ht.1 hl
  have sub := hl.1.transitive ω (hl.1.transitive θ tl ω wt)
  obtain ⟨A, P, read, data⟩ := r.graph_union hl.1 graph
  exact theoremOne_of_ladders r.extZ (r.omega hw) (r.hartogs ow ht thetaCard)
    (r.hartogs ht.1 hl lambdaCard) data (r.hits read dense) (r.columns read sub graph.edges book)

end Run

/-- The graph forcing required in the prepared model. The only conclusions
assumed about generic extensions are cardinal preservation at the two
specified ordinals and GCH. -/
def GraphForcing (Z : M.Models ZFC) : Prop :=
  ∃ ω θ L B R z p T S : M.Domain, M.IsOmega ω ∧
    M.IsHartogsNumber (pairs Z) θ ω ∧ M.IsHartogsNumber (pairs Z) L θ ∧
    Cond_order_d M B R z ∧ M.mem p B ∧ p ≠ z ∧
    GraphOrder Z B R z L θ T S ∧ Bookkeeping M B R z L θ ω T ∧
    HitDensity M B R z L θ T ∧
    ∀ G, G p → ∀ r : Run M B R z G,
      r.N.IsCardinal (pairs r.extZ) (r.j θ) ∧ r.N.IsCardinal (pairs r.extZ) (r.j L) ∧
      r.N.SatisfiesSentence (gch_sentence_l kpair_convention_l)

theorem graph_stage {V : Structure.{0}} (ready : Ready V) (build : GraphForcing ready.zfc) :
    Stage ready (fun N => N.SatisfiesSentence TheoremOneGraph) := by
  obtain ⟨ω, θ, L, B, R, z, p, T, S, hw, ht, hl, O, pb, pn, graph, book, dense, pres⟩ := build
  refine ⟨B, R, z, p, O, pb, pn, fun G gen hp => ?_⟩
  obtain ⟨r⟩ := run_exists ready.zfc O gen
  obtain ⟨tc, lc, gch⟩ := pres G hp r
  exact ⟨gch, r.theoremOne hw ht hl graph book dense tc lc⟩

end Erdos739.Forcing

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

noncomputable def TheoremOneTheory : SetTheory.Theory :=
  fun t => Base t ∨ t = TheoremOneGraph

def TheoremOneConsistency : Prop := Consistent ZFC → Consistent TheoremOneTheory

theorem gapConsistency_of_theoremOne (h : TheoremOneConsistency) : GapConsistency := by
  intro con
  obtain ⟨M, hm, _⟩ := countable_model (Or.inl (Or.inl (.zf .extensionality))) (h con)
  have Z : M.Models ZFC := ⟨hm.1, fun s hs => hm.2 s (Or.inl (Or.inl hs))⟩
  refine FirstOrderSemantics.consistent_l (M := M) ⟨hm.1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact hm.2 s (Or.inl hs)
  · exact gap_of_theoremOne Z (hm.2 _ (Or.inr rfl))

namespace Forcing

theorem theoremOneConsistency_of_construction {Prepared : Structure.{0} → Prop}
    (prepare : ∀ M, ∀ r : Ready M, Stage r Prepared)
    (build : ∀ M, ∀ r : Ready M, Prepared M → GraphForcing r.zfc) : TheoremOneConsistency := by
  intro h
  obtain ⟨M, rm⟩ := initial h
  obtain ⟨V, rv, data⟩ := realize (prepare M rm)
  obtain ⟨N, rn, graph⟩ := realize (graph_stage rv (build V rv data))
  refine FirstOrderSemantics.consistent_l (M := N) ⟨rn.zfc.1, fun t ht => ?_⟩
  rcases ht with (ht | rfl) | rfl
  · exact rn.zfc.2 t ht
  · exact rn.gch
  · exact graph

theorem relativeConsistency_of_construction {Prepared : Structure.{0} → Prop}
    (prepare : ∀ M, ∀ r : Ready M, Stage r Prepared)
    (build : ∀ M, ∀ r : Ready M, Prepared M → GraphForcing r.zfc) : RelativeConsistency :=
  relativeConsistency_of_gap (gapConsistency_of_theoremOne
    (theoremOneConsistency_of_construction prepare build))

end Forcing
end Erdos739
