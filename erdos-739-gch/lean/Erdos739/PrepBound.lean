module

public import Erdos739.PrepDecide

@[expose] public section

/-! # A ground bound for the values decided in a single round -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel
variable {B R z b a τ X Y ω θ L E d p q : M.Domain}
  {Z : M.Models ZFC} (O : ProductOrder (pairs Z) ω θ L E B R z)
  (params : Parameters (pairs Z) ω θ L E)

theorem Decides.enlarge (dec : Decides B R z b τ p d X) (sub : M.MemberSubset X Y) :
    Decides B R z b τ p d Y := by
  intro j hj
  obtain ⟨x,hx,old⟩ := dec j hj
  exact ⟨x, sub x hx, old⟩

theorem Decides.lower (dec : Decides B R z b τ p d Y)
    (ord : Cond_order_d M B R z) (zf : M.Models ZF)
    (bb : M.mem b B) (name : Name_d M B τ) (pb : M.mem p B) (qp : Below_d M B R z q p) :
    Decides B R z b τ q d Y := by
  intro j hj
  obtain ⟨x,hx,old⟩ := dec j hj
  exact ⟨x,hx, old_value_lower_l ord zf bb name p q pb qp old⟩

include params in
theorem countable_bound {Y} (sub : M.MemberSubset Y θ)
    (small : M.CardinalLessOrEqual (pairs Z) Y ω) :
    ∃ h, M.mem h θ ∧ M.MemberSubset Y h := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  have ord := params.theta.1
  obtainₛ U, union := ⟪⋃ Y⟫
  have ou : M.IsOrdinal U := by
    apply KP.ordinal_of_transitive_l kp
    · intro v hv t tv
      obtain ⟨x,hx,vx⟩ := (union v).mp hv
      exact (union t).mpr ⟨x,hx,(ord.mem (sub x hx)).transitive _ vx _ tv⟩
    · intro v hv
      obtain ⟨x,hx,vx⟩ := (union v).mp hv
      exact (ord.mem (sub x hx)).mem vx
  have uc := ZFC.countable_union_l (pairs Z) Z params.omega small union
    (fun x hx => (params.theta.2 x (ord.mem (sub x hx))).mp (sub x hx))
  obtain ⟨h,ht,uh⟩ := (params.limit zf).2.2 U ((params.theta.2 U ou).mpr uc)
  refine ⟨h,ht,fun x hx => ?_⟩
  have xu : M.MemberSubset x U := fun y hy => (union y).mpr ⟨x,hx,hy⟩
  have nu : ¬ M.mem U x := fun ux => KP.mem_irrefl_d kp U (xu U ux)
  rcases ord.compare_eq_l zf.1 (sub x hx) ht with eq | lt | gt
  · exact (nu (eq.symm ▸ uh)).elim
  · exact lt
  · exact (nu ((ord.mem (sub x hx)).transitive _ gt _ uh)).elim

include O params

theorem ProductOrder.distributive : Distributive_d (M := M) B R z ω :=
  closed_distributive_l O.order (ZFC.models_zf_l Z) (ZFC.dc_l (pairs Z) Z params.omega)
    params.omega (O.closed params)

/-- A single strengthening decides a whole initial segment, and every
decided value is strictly below one old countable ordinal. -/
theorem decide_bounded (h : Certified M B R z b a τ θ θ)
    (dt : M.mem d θ) (pa : Below_d M B R z p a) :
    ∃ q, Below_d M B R z q p ∧ ∃ v, M.mem v θ ∧ Decides B R z b τ q d v := by
  have zf := ZFC.models_zf_l Z
  have small := (params.theta.2 d (params.theta.1.mem dt)).mp dt
  obtain ⟨x,xp,dec⟩ := h.decide O.order zf (O.distributive params)
    (params.theta.1.transitive d dt) small p pa
  have xa := below_trans_l O.order h.below.1 xp pa
  let I := pairs Z
  obtainₛ Y, im, f, fn, gr := ⟪j ∈ d ↦ y | y ∈ θ ∧ old_value_sat_l(B,R,z,b,τ,x,j,y)⟫ using I
  case total => exact dec
  case unique => exact fun _ _ _ _ h₁ h₂ => h.unique O.order zf xa h₁.2 h₂.2
  have sub : M.MemberSubset Y θ := by
    intro y hy
    obtain ⟨_,_,ht,_⟩ := (im y).mp hy
    exact ht
  obtain ⟨g, inj⟩ := ZFC.surjection_bound_l I Z fn (by
    intro y hy
    obtain ⟨j,hj,hv⟩ := (im y).mp hy
    exact ⟨j,hj,(gr j y).mpr ⟨hj,hv⟩⟩)
  obtain ⟨k, dk⟩ := small
  obtain ⟨v,vt,yv⟩ := countable_bound params sub (ZF.exists_compositionInjection zf I inj dk)
  refine ⟨x,xp,v,vt,fun j hj => ?_⟩
  obtain ⟨y,yt,old⟩ := dec j hj
  exact ⟨y,yv y ((im y).mpr ⟨j,hj,yt,old⟩),old⟩

end Erdos739.Prep
