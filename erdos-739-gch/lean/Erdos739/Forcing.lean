module

public import Erdos739.Gap
public import YesMetaZFC.SetTheory.InnerModel.GCH.Model
public import YesMetaZFC.Model.Forcing.Extension.Generic
public import YesMetaZFC.Model.Forcing.Extension.Choice
public import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

@[expose] public section

/-!
# Reduction to the two set forcings of Theorem 1

This module gives the general reduction. The prepared data are specified
in Erdos739.Profiles, and Erdos739.Construction states the two forcing requirements.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel

/-- Run Gödel's construction in a model obtained by completeness. -/
theorem consistent_base (h : Consistent ZFC) : Consistent Base := by
  obtain ⟨M, Z, _⟩ := countable_model (.zf .extensionality) h
  exact FirstOrderSemantics.consistent_l (l_model_gch_l (ZFC.models_zf_l Z))

/-- Starting from consistency of ZFC + GCH, as in the paper, gives an equivalent target. -/
theorem relativeConsistency_iff_over_gch :
    RelativeConsistency ↔ (Consistent Base → Consistent CounterTheory) := by
  constructor
  · intro rc h
    obtain ⟨M, hm, _⟩ := countable_model (Or.inl (.zf .extensionality)) h
    have Z : M.Models ZFC := ⟨hm.1, fun s hs => hm.2 s (Or.inl hs)⟩
    exact rc (FirstOrderSemantics.consistent_l Z)
  · exact fun rc h => rc (consistent_base h)

/-- External countability lets us find a generic over this model. -/
structure Ready (M : Structure.{0}) : Prop where
  zfc : M.Models ZFC
  gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)
  countable : ∃ e : Nat → M.Domain, Function.Surjective e

theorem initial (h : Consistent ZFC) : ∃ M, Ready M := by
  obtain ⟨M, hm, e⟩ := countable_model (Or.inl (.zf .extensionality)) (consistent_base h)
  exact ⟨M, ⟨hm.1, fun t ht => hm.2 t (Or.inl ht)⟩, hm.2 _ (Or.inr rfl), e⟩

/-- Exhibit an internal order and a nonzero condition. Every generic through
that condition must give both GCH and the stage's conclusion in the same model. -/
def Stage {M : Structure.{0}} (r : Ready M) (Q : Structure.{0} → Prop) : Prop :=
  ∃ B R z p : M.Domain, Cond_order_d M B R z ∧ M.mem p B ∧ p ≠ z ∧
    ∀ G, Generic_d M B R z G → G p →
      let N := extension_l M (ZFC.models_zf_l r.zfc) B R z G
      N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧ Q N

/-- The truth lemma is available for either GCH or the closed gap sentence. -/
theorem sentence_of_forced {M : Structure.{0}} (r : Ready M)
    {B R z p : M.Domain} (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (gen : Generic_d M B R z G) (hp : G p)
    (t : Sentence) (ht : Forces_d M B R z t.formula ⟨Fin.elim0, fun _ => p⟩ p) :
    (extension_l M (ZFC.models_zf_l r.zfc) B R z G).SatisfiesSentence t := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (forcing_closed_truth_l (ZFC.models_zf_l r.zfc) O gen t.formula t.freeClosed
    ⟨Fin.elim0, fun _ => p⟩ ⟨Fin.elim0, f⟩ (fun i => Fin.elim0 i)).mp ⟨p, hp, ht⟩

/-- The quotient of internal names stays externally countable, so the first
extension can serve as the ground model for the second forcing. -/
theorem realize {M : Structure.{0}} {r : Ready M} {Q} (stage : Stage r Q) :
    ∃ N, Ready N ∧ Q N := by
  obtain ⟨e, onto⟩ := r.countable
  obtain ⟨B, R, z, p, O, hp, ne, ok⟩ := stage
  obtain ⟨G, gen, hpG⟩ := internal_generic_l O e onto hp ne
  obtain ⟨hg, hq⟩ := ok G gen hpG
  refine ⟨extension_l M (ZFC.models_zf_l r.zfc) B R z G,
    ⟨preserves_zfc_l O r.zfc gen, hg, ?_⟩, hq⟩
  exact extension_countable_l (ZFC.models_zf_l r.zfc) e onto

/-- The two hypotheses correspond to the preparation R × D and the
graph forcing P_Λ. The second one must establish the concrete ℵ₁ gap. -/
theorem gapConsistency_of_two_stages {Prepared : Structure.{0} → Prop}
    (prepare : ∀ M, ∀ r : Ready M, Stage r Prepared)
    (build : ∀ M, ∀ r : Ready M, Prepared M →
      Stage r (fun N => N.SatisfiesSentence AlephOneGap)) : GapConsistency := by
  intro h
  obtain ⟨M, rm⟩ := initial h
  obtain ⟨N, rn, data⟩ := realize (prepare M rm)
  obtain ⟨W, rw', gap⟩ := realize (build N rn data)
  refine FirstOrderSemantics.consistent_l (M := W) ⟨rw'.zfc.1, fun t ht => ?_⟩
  rcases ht with (ht | rfl) | rfl
  · exact rw'.zfc.2 t ht
  · exact rw'.gch
  · exact gap

theorem relativeConsistency_of_two_stages {Prepared : Structure.{0} → Prop}
    (prepare : ∀ M, ∀ r : Ready M, Stage r Prepared)
    (build : ∀ M, ∀ r : Ready M, Prepared M →
      Stage r (fun N => N.SatisfiesSentence AlephOneGap)) : RelativeConsistency :=
  relativeConsistency_of_gap (gapConsistency_of_two_stages prepare build)

end Erdos739.Forcing
