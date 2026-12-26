module

public import Erdos739.Interpretation
public import YesMetaZFC.Model.SetTheory.ProjectCompleteness

@[expose] public section

/-! # Syntactic consistency, countable countermodels and nonderivability -/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

/-- Henkin completeness. Countability is external, with no transitivity assumption. -/
theorem countable_model {T : SetTheory.Theory} (ext : T Axioms.extensionality)
    (h : Consistent T) :
    ∃ M : Structure.{0}, M.Models T ∧ ∃ e : Nat → M.Domain, Function.Surjective e := by
  obtain ⟨U, hU, E, onto⟩ := Logic.FirstOrder.Completeness.enumerated_model_m
    (Automation.SyntaxNatCoding.schedule pure_symbols_l) h
  have he := FirstOrderSemantics.extensional_iff_l.mp
    (hU _ ⟨Axioms.extensionality, ext, rfl⟩)
  exact ⟨FirstOrderSemantics.reduct U, (FirstOrderSemantics.models_iff he T).mp hU,
    E .set, onto .set⟩

/-- It suffices to construct one model in any universe. -/
theorem consistent_of_counterexample {M : Structure.{u}} (Z : M.Models ZFC)
    (gch : GCH_d (pairs Z)) (witness : HasCounterexample Z) : Consistent CounterTheory :=
  FirstOrderSemantics.consistent_l (counterTheory_iff.mpr ⟨Z, gch, witness⟩)

/-- The model-theoretic statement avoids explicit codes for graph formulas. -/
theorem relativeConsistency_iff_countermodel :
    RelativeConsistency ↔
      (Consistent ZFC → ∃ (M : Structure.{0}) (Z : M.Models ZFC),
        GCH_d (pairs Z) ∧ HasCounterexample Z ∧
          ∃ e : Nat → M.Domain, Function.Surjective e) := by
  constructor
  · intro rc h
    obtain ⟨M, hm, enum⟩ := countable_model (Or.inl (Or.inl (.zf .extensionality))) (rc h)
    obtain ⟨Z, gch, witness⟩ := counterTheory_iff.mp hm
    exact ⟨M, Z, gch, witness, enum⟩
  · intro build h
    obtain ⟨M, Z, gch, witness, _⟩ := build h
    exact consistent_of_counterexample Z gch witness

private theorem base_extensionality : Derives Base Axioms.extensionality := by
  have mem : fo_theory Base (fo_sentence Axioms.extensionality) :=
    ⟨_, Or.inl (.zf .extensionality), rfl⟩
  unfold YesMetaZFC.SetTheory.Definitional.Project.Derives
  simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using
    (Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) mem)

/-- The two conclusions that matter here are equivalent by soundness and completeness. -/
theorem counterTheory_iff_not_derives :
    Consistent CounterTheory ↔ ¬ Derives Base Galvin := by
  rw [FirstOrderSemantics.not_derives_iff_countermodel_l base_extensionality]
  constructor
  · intro hc
    obtain ⟨M, hm, _⟩ := countable_model (Or.inl (Or.inl (.zf .extensionality))) hc
    have Z : M.Models ZFC := ⟨hm.1, fun t ht => hm.2 t (Or.inl (Or.inl ht))⟩
    exact ⟨M, ⟨hm.1, fun t ht => hm.2 t (Or.inl ht)⟩,
      (satisfies_notGalvin_iff Z).mp (hm.2 _ (Or.inr rfl))⟩
  · rintro ⟨M, hm, no⟩
    have Z : M.Models ZFC := ⟨hm.1, fun t ht => hm.2 t (Or.inl ht)⟩
    refine FirstOrderSemantics.consistent_l (M := M) ⟨hm.1, fun t ht => ?_⟩
    rcases ht with ht | rfl
    · exact hm.2 t ht
    · exact (satisfies_notGalvin_iff Z).mpr no

theorem relativeConsistency_iff_not_derives :
    RelativeConsistency ↔ (Consistent ZFC → ¬ Derives Base Galvin) :=
  ⟨fun rc h => counterTheory_iff_not_derives.mp (rc h),
    fun no h => counterTheory_iff_not_derives.mpr (no h)⟩

end Erdos739
