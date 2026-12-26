module

public import Erdos739.Requests

@[expose] public section

/-!
# Which part of a selected history may be copied?

At step i the visible labels satisfy π(ζ) < i. Copying stops at a cut in
the order of stages ζ. The labels need not respect that order.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {π i ξ ζ f g u v w : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Visible / visible_m[𝒞] (π i ξ u v) in M using I :=
  ⟪∀ ζ j, (ζ ∈ ξ ∨ Formula.satisfies_extensionalEq_iff_eq(ζ,ξ)) →
    pairIn(ζ,j,π) → j ∈ i → AgreeAt(u,v,j)⟫

/-- At ξ copy precisely when all visible guesses through ξ match and
the two visible profile prefixes agree. -/
set_predicate CopyAt / copyAt_m[𝒞] (π i ξ f u g v) in M using I :=
  ⟪AgreeBelow(f,g,i) ∧ Visible(π,i,ξ,u,v)⟫

end

/-- Copied columns form an initial segment in stage order. -/
theorem CopyAt.earlier (o : M.IsOrdinal ξ) (lt : M.mem ζ ξ)
    (copy : CopyAt I π i ξ f u g v) : CopyAt I π i ζ f u g v := by
  refine ⟨copy.1, fun η j le label ji => ?_⟩
  have h : M.mem η ξ := le.elim (o.transitive ζ lt η) (fun eq => eq.symm ▸ lt)
  exact copy.2 η j (.inl h) label ji

/-- A change in future guesses cannot change the copy decision at ξ. -/
theorem copyAt_iff (same : Visible I π i ξ u w) :
    CopyAt I π i ξ f u g v ↔ CopyAt I π i ξ f w g v := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro old η j le label ji c
    exact (same η j le label ji c).symm.trans (old η j le label ji c)
  · intro new η j le label ji c
    exact (same η j le label ji c).trans (new η j le label ji c)

/-- The dependence invariant is preserved by a selected step. The graph,
selected column and prescribed vertex are fixed across all histories. -/
theorem update_independent (same : Visible I π i ξ u w)
    (old : M.Domain → M.Domain) (agree : old u = old w)
    (extend : M.Domain → M.Domain) (selected : M.Domain)
    [Decidable (CopyAt I π i ξ f u g v)] [Decidable (CopyAt I π i ξ f w g v)] :
    (if CopyAt I π i ξ f u g v then selected else extend (old u)) =
    (if CopyAt I π i ξ f w g v then selected else extend (old w)) := by
  by_cases h : CopyAt I π i ξ f u g v
  · rw [ite_eq_left h, ite_eq_left ((copyAt_iff same).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (copyAt_iff same).mpr h), agree]

/-- Section 6(i). If the value at t agrees with the proposed value at y,
the column was copied through ξ, its label precedes d, and the selected
condition decided the required answer at t. Passage to the restricted
order is a separate use of the complete projection in Lemma 4. -/
theorem copied_entry {Z L θ E μ B R z b τ slots F σ a t e j c k : M.Domain}
    {req : Request M} (ext : Extensional M) (o : M.IsOrdinal θ)
    (profiles : Profiles I Z L θ E) (table : ColumnOrder M B R z L μ F)
    (eb : M.mem e B) (en : e ≠ z) (it : M.mem i θ) (di : M.mem req.d i)
    (eligible : req.Eligible I g v) (witness : req.Witness I B R z b τ Z L slots t e)
    (slot : Slot I slots j F σ) (label : M.PairMember I ξ j π)
    (af : M.PairMember I a f Z) (colour : M.PairMember I j c f)
    (answer : M.PairMember I j k u)
    (step : (¬ M.mem c E) ∨ (CopyAt I π i ξ f u g v ∧ Occurs F e t c)) :
    CopyAt I π i ξ f u g v ∧ M.mem j req.d ∧ Nentry_d B R z b σ t k e := by
  have hf := Rows.row profiles.1 af
  obtain ⟨copy, tc⟩ := step.resolve_left (fun h => h (hf.output_mem_of_pairMember colour))
  obtain ⟨_, ⟨a', h, _, ah, ⟨δ, succ, cut⟩, reports⟩, answers⟩ := witness
  have dt := o.transitive i it req.d di
  have diff : ¬ AgreeAt I f h req.d := by
    intro eq
    apply eligible.1.2
    intro n
    exact (copy.1 req.d di n).symm.trans ((eq n).trans
      (((cut.2 req.d n).trans (and_iff_right succ.predecessor_mem)).symm))
  obtain ⟨m, _, jm⟩ := (Rows.row profiles.1 ah).2.2 j (hf.input_mem_of_pairMember colour)
  have mc := table.unique e eb en t m c (reports j F σ slot m jm) tc
  have jd := profiles.before_split ext o af ah dt diff colour (mc ▸ jm)
  have ji := (o.mem it).transitive req.d di j jd
  have vk := (copy.2 ξ j (.inr rfl) label ji k).mp answer
  exact ⟨copy, jd, answers j F σ slot jd k ((eligible.2 j jd k).mp vk)⟩

end Erdos739.Forcing
