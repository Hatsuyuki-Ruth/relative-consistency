module

public import Erdos739.PrepSize
public import YesMetaZFC.Model.Forcing.CCC.Predense
public import YesMetaZFC.Model.Forcing.Ground.SmallMeasureBase

@[expose] public section

/-!
# Nice names for subsets of a ground set

For every possible element, retain a small predense family of positive
conditions witnessing membership. A generic meets this family exactly
when it meets the original set of witnesses.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing YesMetaZFC.SetTheory.InnerModel

set_predicate Supports / supports_m (B R z b t i D) in M :=
  ⟪(∀ p ∈ D, p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧ Sm_hit_d(b,t,p,i)) ∧
    ∀ q ∈ B, (∃ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧
      Sm_hit_d(b,t,p,i) ∧ Cmp_d(B,R,z,q,p)) → ∃ v ∈ D, Cmp_d(B,R,z,q,v)⟫

variable {θ B R z b t i D U : M.Domain} {Z : M.Models ZFC}
  (O : Cond_order_d M B R z) (cc : Ccc_d M (pairs Z) θ B R z)
  (pool : ∀ s, M.MemberSubset s B → M.CardinalLessOrEqual (pairs Z) s θ → M.mem s U)

include O cc pool

theorem support_exists (b t i : M.Domain) : ∃ D, M.mem D U ∧ Supports B R z b t i D := by
  have zf := ZFC.models_zf_l Z
  obtainₛ A, spec := ⟪p ∈ B | p ≠ z ∧ Sm_hit_d(b,t,p,i)⟫
  have pos : ∀ p, M.mem p A → M.mem p B ∧ p ≠ z :=
    fun p hp => ⟨((spec p).mp hp).1, ((spec p).mp hp).2.1⟩
  obtain ⟨F,sub,small,pre⟩ := ccc_predense_l O Z cc pos
  have bound : M.MemberSubset F B := fun p hp => (pos p (sub p hp)).1
  refine ⟨F,pool F bound small,fun p hp => (spec p).mp (sub p hp),?_⟩
  rintro q hq ⟨p,hp,pn,ph,cmp⟩
  exact pre q hq ⟨p,(spec p).mpr ⟨hp,pn,ph⟩,cmp⟩

/-- The function choosing a family at each coordinate belongs to the ground model. -/
theorem nice_name (b t X : M.Domain) :
    ∃ F, M.IsSetFunctionFromTo (pairs Z) F X U ∧
      ∀ i D, Entry_d M i D F → Supports B R z b t i D := by
  let ρ := ((((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push z).push b).push t
  let φ : BinarySchema 5 :=
    {code := closedₛ (supports_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest)}
  have read i D : φ.denote ρ i D ↔ Supports B R z b t i D := readₛ supports_sat_l Z.1 ..
  obtain ⟨F,hf,ok⟩ := ZFC.uniformize_formula_l (pairs Z) Z φ ρ (X := X) (Y := U) (by
    intro i _
    obtain ⟨D,hd,h⟩ := support_exists O cc pool b t i
    exact ⟨D,hd,(read i D).mpr h⟩)
  exact ⟨F,hf,fun i D h => (read i D).mp (ok i D h)⟩

omit O cc pool in
theorem Supports.meets {G : M.Domain → Prop} (r : Run M B R z G) (h : Supports B R z b t i D) :
    (∃ p, G p ∧ Sm_hit_d b t p i) ↔ ∃ v, M.mem v D ∧ G v := by
  constructor
  · rintro ⟨p,gp,hit⟩
    have zf := ZFC.models_zf_l r.zfc
    obtainₛ A, spec := ⟪s ∈ B | ∃ v ∈ D, entry_sat_l(s,v,R)⟫
    have dense : Dense_d M B R z (fun s => M.mem s A) p := by
      intro q qp
      have cmp : Cmp_d M B R z q p := ⟨q,below_refl_l r.order qp.1 qp.2.1,qp.2.2⟩
      obtain ⟨pb,pn⟩ := r.gen.proper _ gp
      obtain ⟨v,hv,s,sq,sv⟩ := h.2 q qp.1 ⟨p,pb,pn,hit,cmp⟩
      exact ⟨s,sq,(spec s).mpr ⟨sq.1,v,hv,sv⟩⟩
    obtain ⟨s,gs,sa⟩ := r.gen.meets _ gp A dense
    obtain ⟨_,v,hv,sv⟩ := (spec s).mp sa
    exact ⟨v,hv,r.gen.upward s v gs (h.1 _ hv).1 sv⟩
  · exact fun ⟨v,hv,gv⟩ => ⟨v,gv,(h.1 _ hv).2.2⟩

end Erdos739.Prep
