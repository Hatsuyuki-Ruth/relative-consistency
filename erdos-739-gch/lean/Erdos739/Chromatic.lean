module

public import Erdos739.Statement
public import YesMetaZFC.SetTheory.Card.ChoiceCardinality
public import YesMetaZFC.SetTheory.Card.BoundedComparison

@[expose] public section

/-!
# The internal chromatic cardinal

Minimize over a set of colourable cardinals *inside* the model. External
well-foundedness and standardness of its natural numbers are unnecessary.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {V E C D κ : M.Domain}

/-- Compose a colouring with an internal injection of palettes. -/
theorem Colourable.mono (Z : M.Models ZF) (h : Colourable I V E C)
    (le : M.CardinalLessOrEqual I C D) : Colourable I V E D := by
  obtain ⟨f, hf, proper⟩ := h
  obtain ⟨j, hj⟩ := le
  obtain ⟨g, hg, eval⟩ := ZF.exists_compositionFunction Z I hf hj.1
  refine ⟨g, hg, ?_⟩
  intro x y d edge xd yd
  obtain ⟨_, a, xa, ad⟩ := (eval x d).mp xd
  obtain ⟨_, b, yb, bd⟩ := (eval y d).mp yd
  have eq := hj.2 a b d ad bd
  exact proper x y a edge xa (eq ▸ yb)

/-- Colouring each vertex by itself gives an initial bound, even when V is empty. -/
theorem Graph.colourable_self (Z : M.Models ZF) (g : Graph I V E) :
    Colourable I V E V := by
  obtain ⟨f, hf⟩ := ZF.exists_identityBijection Z I V
  refine ⟨f, hf.1.1, ?_⟩
  intro x y c edge xc yc
  have eq := hf.1.2 x y c xc yc
  exact g.2.2.1 x (eq ▸ edge)

private theorem embeds_of_equiv (h : M.Equinumerous I C D) : M.CardinalLessOrEqual I C D := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1⟩

/-- The least colourable cardinal exists and embeds into every working palette. -/
theorem exists_chromatic (Z : M.Models ZFC) (g : Graph I V E) :
    ∃ μ, M.IsCardinal I μ ∧ ChromaticEq I V E μ := by
  let zf := ZFC.models_zf_l Z
  let kp := ZF.modelsKP zf
  obtain ⟨ν, cardν, sizeV⟩ := ZFC.cardinal_rep_l I Z V
  have colν := (g.colourable_self zf).mono zf (embeds_of_equiv (sizeV.symm zf I))
  obtain ⟨δ, hd⟩ := ZF.exists_hartogsNumber zf I ν
  have νδ := (hd.2 ν cardν.1).mpr (embeds_of_equiv (Structure.Equinumerous.refl zf I ν))
  obtainₛ A, spec := ⟪α ∈ δ | Formula.satisfies_isCardinal_iff(α) ∧ Colourable(V,E,α)⟫ using I
  obtain ⟨μ, member, least⟩ := KP.mem_minimal_exists_d kp
    (show ∃ a, M.mem a A from ⟨ν, (spec ν).mpr ⟨νδ, cardν, colν⟩⟩)
  obtain ⟨μδ, cardμ, colμ⟩ := (spec μ).mp member
  refine ⟨μ, cardμ, colμ, ?_⟩
  intro P colP
  obtain ⟨β, cardβ, sizeP⟩ := ZFC.cardinal_rep_l I Z P
  rcases KP.ordinal_trichotomy_l kp cardμ.1 cardβ.1 with eq | lt | gt
  · exact eq ▸ embeds_of_equiv sizeP
  · obtain ⟨j, hj⟩ := ZF.exists_inclusionInjection zf I (cardβ.1.transitive μ lt)
    obtain ⟨f, hf⟩ := sizeP
    exact ZF.exists_compositionInjection zf I hj hf.1
  · have colβ := colP.mono zf (embeds_of_equiv (sizeP.symm zf I))
    exact (least β ((spec β).mpr ⟨hd.1.transitive μ μδ β gt, cardβ, colβ⟩) gt).elim

/-- The model's least colourable cardinal, selected from its own domain. -/
noncomputable def chromatic (Z : M.Models ZFC) (g : Graph I V E) : M.Domain :=
  Classical.choose (exists_chromatic Z g)

theorem chromatic_spec (Z : M.Models ZFC) (g : Graph I V E) :
    M.IsCardinal I (chromatic Z g) ∧ ChromaticEq I V E (chromatic Z g) :=
  Classical.choose_spec (exists_chromatic Z g)

theorem chromatic_eq_iff (Z : M.Models ZFC) (g : Graph I V E) (hk : M.IsCardinal I κ) :
    chromatic Z g = κ ↔ ChromaticEq I V E κ := by
  obtain ⟨hc, col, least⟩ := chromatic_spec Z g
  constructor
  · intro eq
    exact eq ▸ (chromatic_spec Z g).2
  · intro h
    let zf := ZFC.models_zf_l Z
    exact hc.eq_of_equinumerous zf I hk
      (ZF.equinumerous_of_cardinalLessOrEqual zf I (least κ h.1) (h.2 _ col))

/-- For initial ordinals, membership expresses strict inequality. -/
theorem lt_chromatic_iff (Z : M.Models ZFC) (g : Graph I V E) (hk : M.IsCardinal I κ) :
    M.mem κ (chromatic Z g) ↔ ¬ Colourable I V E κ := by
  obtain ⟨hc, col, least⟩ := chromatic_spec Z g
  let zf := ZFC.models_zf_l Z
  constructor
  · exact fun lt h => ZF.cardinal_not_le_member_l I zf hc lt (least κ h)
  · intro h
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) hk.1 hc.1 with eq | lt | gt
    · exact (h (eq ▸ col)).elim
    · exact lt
    · exact (h (col.mono zf (ZF.exists_inclusionInjection zf I
        (hk.1.transitive _ gt)))).elim

end Erdos739
