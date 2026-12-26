module

public import Erdos739.PrepPower
public import Erdos739.PrepThinning
public import YesMetaZFC.SetTheory.Card.Finite

@[expose] public section

/-!
# Preservation of cardinals and cofinalities for the preparation

Every small subset of a ground model set lies in a small set in the ground model.
Countable sets use closure. Larger sizes use the λ-chain condition.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing
variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop}
  (r : Run M B R z G) (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (data : Parameters (pairs r.zfc) ω θ L E)
  (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

/-- The chain condition handles all indices at or above its bound. -/
theorem cover_large {κ α X : M.Domain} {T : r.N.Domain} (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ)
    (cc : Ccc_d M (pairs r.zfc) θ B R z)
    (ok : M.IsOrdinal κ) (wk : M.mem ω κ) (ak : M.mem α κ) (at' : ¬ M.mem α θ)
    (sub : r.N.MemberSubset T (r.j X))
    (small : r.N.CardinalLessOrEqual (pairs r.extZ) T (r.j α)) :
    ∃ A μ, M.MemberSubset A X ∧ M.mem μ κ ∧ M.CardinalLessOrEqual (pairs r.zfc) A μ ∧
      r.N.MemberSubset T (r.j A) := by
  have zf := ZFC.models_zf_l r.zfc
  let I := pairs r.zfc
  have tk : M.mem θ κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) (ok.mem ak) oθ with eq | lt | gt
    · exact eq ▸ ak
    · exact (at' lt).elim
    · exact ok.transitive _ ak _ gt
  obtain ⟨μ,mk,inf,tm,am⟩ := ZF.common_cardinal_l I zf ok wk tk ak
  obtain ⟨W,square⟩ := ZF.exists_cartesianProduct zf I μ μ
  obtain ⟨A,hA,aw,cover⟩ := ccc_set_cover_l r.order r.zfc r.gen cc r.accepted tm am square
    r.j r.inj r.full r.checks sub small
  have self : M.CardinalLessOrEqual I μ μ := ZF.exists_inclusionInjection zf I (fun _ => id)
  have wm := ZF.infinite_product_l I zf hw inf self self square
  exact ⟨A,μ,hA,mk,compose_bound zf aw wm,cover⟩

/-- A common sufficient condition for preserving cardinals and
cofinalities in either forcing extension. -/
def SmallCover (r : Run M B R z G) (ω : M.Domain) : Prop :=
  ∀ {κ α X : M.Domain} {T : r.N.Domain}, M.IsOrdinal κ → M.mem ω κ → M.mem α κ →
    r.N.MemberSubset T (r.j X) → r.N.CardinalLessOrEqual (pairs r.extZ) T (r.j α) →
      ∃ A μ, M.MemberSubset A X ∧ M.mem μ κ ∧ M.CardinalLessOrEqual (pairs r.zfc) A μ ∧
        r.N.MemberSubset T (r.j A)

include O data gch in

/-- The size is allowed to increase to a new bound still below κ. -/
theorem small_cover {κ α X : M.Domain} {T : r.N.Domain}
    (ok : M.IsOrdinal κ) (wk : M.mem ω κ) (ak : M.mem α κ)
    (sub : r.N.MemberSubset T (r.j X))
    (small : r.N.CardinalLessOrEqual (pairs r.extZ) T (r.j α)) :
    ∃ A μ, M.MemberSubset A X ∧ M.mem μ κ ∧ M.CardinalLessOrEqual (pairs r.zfc) A μ ∧
      r.N.MemberSubset T (r.j A) := by
  have ze := ZFC.models_zf_l r.extZ
  by_cases at' : M.mem α θ
  · have count := compose_bound ze small (lift_bound r (data.initial_small at'))
    obtain ⟨A,sub',hA,rfl⟩ := (preservation r O data).subsets X T sub count
    exact ⟨A,ω,sub',wk,hA,fun _ => id⟩
  exact cover_large r data.omega data.theta.1 (chain_condition O data (ground_thinning data gch))
    ok wk ak at' sub small

section
variable (hw : M.IsOmega ω) (covers : SmallCover r ω)
include hw covers

theorem SmallCover.cardinals {κ} (card : M.IsCardinal (pairs r.zfc) κ) :
    r.N.IsCardinal (pairs r.extZ) (r.j κ) := by
  have zf := ZFC.models_zf_l r.zfc
  have ze := ZFC.models_zf_l r.extZ
  let J := pairs r.extZ
  have ow := hw.isOrdinal (ZF.modelsKP zf)
  refine ⟨image_ordinal_l (N := r.N) r.j r.inj r.full zf.1
    (internal_foundation_l r.order zf r.gen) card.1, ?_⟩
  intro β bk eq
  obtain ⟨f,hf⟩ := eq.symm ze J
  have small : r.N.CardinalLessOrEqual J (r.j κ) β := ⟨f,hf.1⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) ow card.1 with e | wk | kw
  · subst κ
    exact ZF.cardinal_not_le_member_l J ze (ZF.omega_cardinal_l J ze (r.omega hw)) bk small
  · obtain ⟨α,ak,rfl⟩ := (r.full κ β).mp bk
    obtain ⟨A,μ,_,mk,am,cover⟩ := covers (X := κ) card.1 wk ak
      (fun _ => id) small
    have sub : M.MemberSubset κ A := fun x hx => r.mem.mp (cover _ (r.mem.mpr hx))
    exact ZF.cardinal_not_le_member_l (pairs r.zfc) zf card mk (restrict_bound zf sub am)
  · exact ZF.finite_ordinal_not_le_l J ze (r.omega hw) _ (r.mem.mpr kw) β bk small

/-- YesMetaZFC represents cofinality of a limit ordinal by the minimum
length of a strictly increasing cofinal sequence. -/
theorem SmallCover.cofinalities {κ δ} (cf : M.IsCofinality (pairs r.zfc) κ δ) :
    r.N.IsCofinality (pairs r.extZ) (r.j κ) (r.j δ) := by
  have zf := ZFC.models_zf_l r.zfc
  have ze := ZFC.models_zf_l r.extZ
  let J := pairs r.extZ
  obtain ⟨g,hg⟩ := cf.2.1
  have card := SmallCover.cardinals r hw covers cf.1
  refine ⟨card, ⟨r.j g,image_cofinal_sequence_l zf ze r.j r.inj r.full hg⟩, ?_⟩
  rintro β ⟨f,hf⟩
  have lim := hf.length_isLimitOrdinal ze
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP ze) card.1 lim.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  obtain ⟨α,ak,rfl⟩ := (r.full κ β).mp gt
  have wk : M.mem ω κ := by
    have sub := (r.omega hw).subset_limitOrdinal (ZF.modelsKP ze) lim
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf)
        (hw.isOrdinal (ZF.modelsKP zf)) (cf.1.1.mem ak) with eq | lt | gt'
    · exact eq.symm ▸ ak
    · exact cf.1.1.transitive _ ak _ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP ze) _ (sub _ (r.mem.mpr gt'))).elim
  obtain ⟨T,ran,un⟩ := hf.isLimit.2.2
  have hT := hf.range_isCofinalSubset ze.1 ran
  have fn := hf.isSetFunctionFromTo
  have onto : r.N.IsSetFunctionFromTo J f (r.j α) T := by
    refine ⟨fn.1,fn.2.1,fun i hi => ?_⟩
    obtain ⟨y,_,iy⟩ := fn.2.2 i hi
    exact ⟨y,(ran y).mpr ⟨i,iy⟩,iy⟩
  have small := ZFC.surjection_bound_l J r.extZ onto (by
    intro y hy
    obtain ⟨i,iy⟩ := (ran y).mp hy
    exact ⟨i,fn.input_mem_of_pairMember iy,iy⟩)
  obtain ⟨A,μ,sub,mk,am,cover⟩ := covers cf.1.1 wk ak hT.2.1 small
  obtain ⟨b,bd,ab⟩ := strict_bound cf sub mk am
  obtain ⟨x,xt,bx⟩ := (un (r.j b)).mp (r.mem.mpr bd)
  have xb := up_subset r ab x (cover x xt)
  have ob := hf.isLimitOrdinal.1.mem (r.mem.mpr bd)
  exact (KP.mem_irrefl_d (ZF.modelsKP ze) _ (ob.transitive x xb _ bx)).elim

end

include O data gch

theorem preserves_cardinals {κ} (card : M.IsCardinal (pairs r.zfc) κ) :
    r.N.IsCardinal (pairs r.extZ) (r.j κ) :=
  SmallCover.cardinals r data.omega (fun {_ _ _ _} => small_cover r O data gch) card

theorem preserves_cofinalities {κ δ} (cf : M.IsCofinality (pairs r.zfc) κ δ) :
    r.N.IsCofinality (pairs r.extZ) (r.j κ) (r.j δ) :=
  SmallCover.cofinalities r data.omega (fun {_ _ _ _} => small_cover r O data gch) cf

end Erdos739.Prep
