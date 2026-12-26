module

public import Erdos739.RequestTags
public import YesMetaZFC.SetTheory.Ideal.ClubLimits

@[expose] public section

/-! # Unused labels in Lemma 6

Above any cut, a club has θ isolated points. Using them
for the temporary labels leaves the club of accumulation points free. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g h i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}

variable (params : Prep.Parameters (pairs Z) ω θ L E)
include params

theorem accumulation_club (club : Oc_club_d θ C) :
    ∃ D, Oc_club_d θ D ∧ M.MemberSubset D C ∧ ∀ x, M.mem x D → Oc_acc_d C x := by
  have zf := ZFC.models_zf_l Z
  obtainₛ D, read := ⟪x ∈ θ | Oc_acc_d(C,x)⟫
  have sub : M.MemberSubset D C :=
    fun x hx => club.1.2 x ((read x).mp hx).1 ((read x).mp hx).2
  refine ⟨D,⟨⟨fun x hx => ((read x).mp hx).1,?_⟩,?_⟩,sub,fun _ hx => ((read _).mp hx).2⟩
  · rintro x xt ⟨⟨y,yx,yd⟩,cof⟩
    refine (read x).mpr ⟨xt,⟨y,yx,sub y yd⟩,fun t tx => ?_⟩
    obtain ⟨s,sx,ts,sd⟩ := cof t tx
    exact ⟨s,sx,ts,sub s sd⟩
  · intro x xt
    obtain ⟨y,yt,xy,acc,_⟩ := oc_common_acc_l (pairs Z) zf params.omega
      (params.omega_lt zf) params.regular.1 club.1.1 club.1.1 club.2 club.2 xt
    exact ⟨y,(read y).mpr ⟨yt,acc⟩,xy⟩

theorem unbounded_size (sub : M.MemberSubset U θ) (unbd : Oc_unbounded_d θ U) :
    M.CardinalLessOrEqual (pairs Z) θ U := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  obtain ⟨κ,hκ,eq⟩ := ZFC.cardinal_rep_l (pairs Z) Z U
  obtain ⟨f,bij⟩ := eq
  have lower : M.MemberSubset θ κ := by
    rcases KP.ordinal_trichotomy_l kp params.theta.1 hκ.1 with e | lt | gt
    · exact fun _ h => e ▸ h
    · exact hκ.1.transitive θ lt
    · obtain ⟨g,b⟩ := Structure.Equinumerous.symm zf (pairs Z)
        (show M.Equinumerous (pairs Z) κ U from ⟨f,bij⟩)
      obtain ⟨x,xt,bd⟩ := Prep.strict_bound params.regular.1 sub gt ⟨g,b.1⟩
      obtain ⟨y,yu,xy⟩ := unbd x xt
      exact (KP.mem_irrefl_d kp x ((params.theta.1.mem xt).transitive y (bd y yu) x xy)).elim
  exact Prep.restrict_bound zf lower ⟨f,bij.1⟩

theorem isolated_labels (club : Oc_club_d θ C) (mt : M.mem m θ) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) θ U ∧
      ∀ y, M.mem y U → M.mem y C ∧ M.mem m y ∧ ¬ Oc_acc_d C y := by
  have zf := ZFC.models_zf_l Z
  have o := params.theta.1
  obtainₛ U, read := ⟪y ∈ C | m ∈ y ∧ ¬ Oc_acc_d(C,y)⟫
  refine ⟨U,unbounded_size params (fun y yu => club.1.1 y ((read y).mp yu).1) ?_,
    fun y yu => (read y).mp yu⟩
  intro x xt
  obtain ⟨t,tt,xa,ma⟩ : ∃ t, M.mem t θ ∧ (x = t ∨ M.mem x t) ∧ (m = t ∨ M.mem m t) := by
    rcases o.compare_eq_l Z.1 xt mt with e | xm | mx
    · exact ⟨m,mt,.inl e,.inl rfl⟩
    · exact ⟨m,mt,.inr xm,.inl rfl⟩
    · exact ⟨x,xt,.inl rfl,.inr mx⟩
  obtainₛ X, spec := ⟪y ∈ C | t ∈ y⟫
  obtain ⟨v,vc,tv⟩ := club.2 t tt
  obtain ⟨y,yx,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
    (show ∃ y, M.mem y X from ⟨v,(spec v).mpr ⟨vc,tv⟩⟩)
  obtain ⟨yc,ty⟩ := (spec y).mp yx
  have lt {a} (h : a = t ∨ M.mem a t) : M.mem a y :=
    h.elim (fun e => e.symm ▸ ty) ((o.mem (club.1.1 _ yc)).transitive t ty a)
  refine ⟨y,(read y).mpr ⟨yc,lt ma,fun acc => ?_⟩,lt xa⟩
  obtain ⟨w,wy,tw,wc⟩ := acc.2 t ty
  exact least w ((spec w).mpr ⟨wc,tw⟩) wy

end Erdos739.Direct.Classification
