module

public import Erdos739.PrepMatching
public import Erdos739.PrepCovering
public import Erdos739.Construction

@[expose] public section

/-!
# The preparation stage of Theorem 1

The ground thinning theorem supplies both the chain condition and the
matching property. Countable closure gives the CH case and the nice-name
bound gives the uncountable cases of GCH.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing

/-- The uncountable cases of the power-set upper bound. -/
def UncountableBounds (Z : M.Models ZFC) : Prop :=
  ∀ ω κ P μ, M.IsOmega ω → M.IsInfiniteCardinal (pairs Z) ω κ → κ ≠ ω →
    M.IsPowerSetOf P κ → M.IsHartogsNumber (pairs Z) μ κ →
      M.CardinalLessOrEqual (pairs Z) P μ

theorem gch_of_bounds (Z : M.Models ZFC)
    (ch : M.SatisfiesSentence (ch_sentence_l kpair_convention_l))
    (upper : UncountableBounds Z) : M.SatisfiesSentence (gch_sentence_l kpair_convention_l) := by
  rw [Structure.satisfiesSentence_iff] at ch ⊢
  intro ρ
  apply (gch_sat_l (pairs Z) Z.1 ⟨Fin.elim0,ρ⟩).mpr
  intro ω κ P μ hw inf pow succ
  apply ZF.hartogs_power_eq_l (pairs Z) (ZFC.models_zf_l Z) pow succ
  by_cases eq : κ = ω
  · subst κ
    obtain ⟨w,Y,θ,ow,yp,ht,small⟩ := (ch_sat_l (pairs Z) Z.1 ⟨Fin.elim0,ρ⟩).mp (ch ρ)
    have ew := ow.eq_l Z.1 hw
    subst w
    have ey := yp.eq Z.1 pow
    subst Y
    have et : θ = μ := Z.1.eq_of_same_members θ μ fun x =>
      ⟨fun h => (succ.2 x (ht.1.mem h)).mpr ((ht.2 x (ht.1.mem h)).mp h),
       fun h => (ht.2 x (succ.1.mem h)).mpr ((succ.2 x (succ.1.mem h)).mp h)⟩
    exact et ▸ small
  · exact upper ω κ P μ hw inf eq pow succ

/-- The full preparation sentence follows from thinning in the ground.
It does not depend on the calculation of the continuum function. -/
theorem prepared {ω θ L E B R z : M.Domain} {G : M.Domain → Prop} (r : Run M B R z G)
    (O : ProductOrder (pairs r.zfc) ω θ L E B R z) (params : Parameters (pairs r.zfc) ω θ L E)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) : Prepared r.N := by
  have thin := ground_thinning params gch
  obtain ⟨T,H,tables⟩ := tables_exist r O params
  obtain ⟨rows,sep⟩ := tables.lemmaTwo_i O params
  have two := omega_two r O params thin
  have data := extension_parameters r O params (two.isCardinal (ZFC.models_zf_l r.extZ) _)
  exact (prepared_iff r.extZ).mpr ⟨_,_,_,_,T,H,data.omega,data.theta,data.lambda,data.even,
    ⟨rows,sep,tables.matching O params thin⟩,tables.diamond O params⟩

theorem preserves_gch {ω θ L E B R z : M.Domain} {G : M.Domain → Prop} (r : Run M B R z G)
    (O : ProductOrder (pairs r.zfc) ω θ L E B R z) (params : Parameters (pairs r.zfc) ω θ L E)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    r.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) := by
  apply gch_of_bounds r.extZ (continuum r O params gch)
  intro w κ P μ hw inf ne pow succ
  have eq := hw.eq_l r.extZ.1 (r.omega params.omega)
  subst w
  exact power_bound gch r O params (chain_condition O params (ground_thinning params gch))
    inf ne pow succ

/-- Lemma 2. There is a countably closed product of size λ with the
λ-chain condition. For every generic, the same check map witnesses
preservation of cardinals and cofinalities in the extension satisfying
GCH, the two profile properties and functional diamond. -/
theorem lemmaTwo (Z : M.Models ZFC)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    ∃ ω θ L E B R z p, Parameters (pairs Z) ω θ L E ∧ ProductOrder (pairs Z) ω θ L E B R z ∧
      Cond_order_d M B R z ∧ M.mem p B ∧ p ≠ z ∧ M.Equinumerous (pairs Z) B L ∧
      Closed_d (pairs Z) B R z ω ∧ Ccc_d M (pairs Z) θ B R z ∧
      ∀ G, Generic_d M B R z G → ∃ r : Run M B R z G,
        r.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧ Prepared r.N ∧
        (∀ κ, M.IsCardinal (pairs Z) κ → r.N.IsCardinal (pairs r.extZ) (r.j κ)) ∧
        (∀ κ δ, M.IsCofinality (pairs Z) κ δ →
          r.N.IsCofinality (pairs r.extZ) (r.j κ) (r.j δ)) := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨ω,θ,L,E,params⟩ := parameters_exist zf (pairs Z)
  obtain ⟨B,R,z,p,O,order,pb,pn,_⟩ := presentation zf params
  have cc := chain_condition O params (ground_thinning params gch)
  have size := ZF.equinumerous_of_cardinalLessOrEqual zf (pairs Z)
    (order_size params gch O) (order_lower params O)
  refine ⟨ω,θ,L,E,B,R,z,p,params,O,order,pb,pn,size,O.closed params,cc,fun G gen => ?_⟩
  obtain ⟨r⟩ := run_exists Z order gen
  exact ⟨r,preserves_gch r O params gch,prepared r O params gch,
    fun _ => preserves_cardinals r O params gch,fun _ _ => preserves_cofinalities r O params gch⟩

theorem prepare : Prepare := by
  intro V base
  obtain ⟨_,_,_,_,B,R,z,p,_,_,order,pb,pn,_,_,_,ext⟩ := lemmaTwo base.zfc base.gch
  refine ⟨B,R,z,p,order,pb,pn,fun G gen _ => ?_⟩
  obtain ⟨r,gch,pre,_⟩ := ext G gen
  exact ⟨gch,pre⟩

/-- A countable model of ZFC + GCH with both preparation objects, from
consistency of ZFC alone. -/
theorem prepared_model (h : Consistent ZFC) : ∃ V, Ready V ∧ Prepared V := by
  obtain ⟨M,base⟩ := initial h
  exact realize (prepare M base)

noncomputable def PreparedTheory : SetTheory.Theory :=
  fun t => Base t ∨ t = Preparation

theorem preparation_consistency (h : Consistent ZFC) : Consistent PreparedTheory := by
  obtain ⟨V,base,pre⟩ := prepared_model h
  refine FirstOrderSemantics.consistent_l (M := V) ⟨base.zfc.1,fun t ht => ?_⟩
  rcases ht with (ht | rfl) | rfl
  · exact base.zfc.2 t ht
  · exact base.gch
  · exact pre

theorem theoremOneConsistency (build : Build) : TheoremOneConsistency :=
  Forcing.theoremOneConsistency prepare build

theorem relativeConsistency (build : Build) : RelativeConsistency :=
  Forcing.relativeConsistency prepare build

end Erdos739.Prep
