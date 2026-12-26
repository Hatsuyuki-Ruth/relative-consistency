module

public import Erdos739.FusionLower
public import YesMetaZFC.Model.SetTheory.TransfiniteChoice

@[expose] public section

/-! # Meeting a sequence of dense sets inside the ground model

The step relation is a first-order formula. Transfinite dependent choice
applies to this formula in the ground model, including when its ordinals
are externally ill-founded. -/

namespace Erdos739.Direct.Fusion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M} {Z : M.Models ZFC}
  {α β γ δ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {F i j k ρ σ η A P D U V Y L c₀ : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Step / step_m[𝒞] (B R z b D F v) in M using I :=
  ⟪below_sat_l(B,R,z,v,b) ∧ (∀ j x, entry_sat_l(j,x,F) → entry_sat_l(v,x,R)) ∧
    ∃ i, Formula.satisfies_isDomain_iff(i,F) ∧ entry_sat_l(i,v,D) ∧
      ∀ δ, CutPoint(F,i,δ) → Reserved(v,δ)⟫

end

def History (Z : M.Models ZFC) (B R z b D F β : M.Domain) : Prop :=
  M.IsRecursiveSequence (pairs Z) (Step (pairs Z) B R z b D) F β

theorem CutPoint.restrict (cut : CutPoint F i δ) (rest : M.IsRestrictionOf (pairs Z) g F i) :
    CutPoint g i δ := by
  intro y
  refine (cut y).trans ⟨?_,?_⟩
  · rintro ⟨j,ji,ρ,A,P,D,K,T,⟨v,jv,pv⟩,yr⟩
    exact ⟨j,ji,ρ,A,P,D,K,T,⟨v,(rest.2 j v).mpr ⟨ji,jv⟩,pv⟩,yr⟩
  · rintro ⟨j,ji,ρ,A,P,D,K,T,⟨v,jv,pv⟩,yr⟩
    exact ⟨j,ji,ρ,A,P,D,K,T,⟨v,((rest.2 j v).mp jv).2,pv⟩,yr⟩

namespace History
variable (rs : History Z B R d.z b D F β)
include rs

theorem read (iv : Entry_d M i v F) :
    Below_d M B R d.z v b ∧ Entry_d M i v D ∧
    (∀ j x, M.mem j i → Entry_d M j x F → Entry_d M v x R) ∧
    ∀ δ, CutPoint F i δ → Reserved v δ := by
  have ib := (rs.1.2.2 i).mpr ⟨v,iv⟩
  obtain ⟨g,rest,vb,prev,k,dom,hit,blank⟩ := rs.2 i ib v iv
  have eq := dom.eq Z.1 (rest.isDomainOf rs.1.2.2 (rs.1.1.transitive i ib))
  subst k
  exact ⟨vb,hit,fun j x ji jx => prev j x ((rest.2 j x).mpr ⟨ji,jx⟩),
    fun _ cut => blank _ (cut.restrict rest)⟩

variable (O : Stage (pairs Z) d H α B R) (ok : d.Valid Z)
include O ok

theorem chain (sub : M.MemberSubset β d.θ) : Chain Z d H α F β := by
  refine ⟨rs.1,ZF.exists_inclusionInjection (ZFC.models_zf_l Z) (pairs Z) sub,?_,?_,?_,?_⟩
  · intro i ib
    obtain ⟨v,iv⟩ := (rs.1.2.2 i).mp ib
    have vb := (rs.read iv).1
    obtain ⟨p,pv,_⟩ := O.unpack vb.1 vb.2.1
    exact ⟨p,v,iv,pv⟩
  · rintro p ⟨_,x,ix,px⟩
    have xb := (rs.read ix).1
    obtain ⟨q,qx,hq⟩ := O.unpack xb.1 xb.2.1
    exact State.Code.unique qx (p := q) (q := p) px ▸ hq
  · rintro i j p q ij ⟨x,ix,px⟩ ⟨y,jy,qy⟩
    exact O.le ok qy px ((rs.read jy).2.2.1 i x ij ix)
  · rintro i p δ ⟨x,ix,px⟩ cut
    exact (reserved_iff (p := p) px).mp ((rs.read ix).2.2.2 δ cut)

/-- The first step starts at b. Later steps use the common strengthening
of the whole history. In both cases we reserve the next cut in advance. -/
theorem bound (sub : M.MemberSubset β d.θ) (bb : M.mem b B) (bn : b ≠ d.z) :
    ∃ w, Below_d M B R d.z w b ∧
      (∀ j x, Entry_d M j x F → Below_d M B R d.z w x) ∧
      ∀ δ, CutPoint F β δ → Reserved w δ := by
  have zf := ZFC.models_zf_l Z
  have h := rs.chain O ok sub
  by_cases nonempty : ∃ i, M.mem i β
  · obtain ⟨δ,q,cut,hq,blank,le⟩ := h.lower ok
    obtain ⟨w,qw⟩ := q.code_exists zf
    have low j x (jx : Entry_d M j x F) : Below_d M B R d.z w x := by
      have xb := (rs.read jx).1
      obtain ⟨p,px,hp⟩ := O.unpack xb.1 xb.2.1
      exact O.below ok qw hq px hp (le p ⟨j,x,jx,px⟩)
    obtain ⟨i,ib⟩ := nonempty
    obtain ⟨v,iv⟩ := (rs.1.2.2 i).mp ib
    refine ⟨w,below_trans_l O.order bb (low i v iv) (rs.read iv).1,low,fun η c => ?_⟩
    have eq := Z.1.eq_of_same_members η δ fun y => (c y).trans (cut y).symm
    subst η
    exact (reserved_iff qw).mpr blank
  · refine ⟨b,below_refl_l O.order bb bn,fun j x jx =>
      (nonempty ⟨j,(rs.1.2.2 j).mpr ⟨x,jx⟩⟩).elim,fun δ cut => ?_⟩
    have empty y (yd : M.mem y δ) : False := by
      obtain ⟨i,ib,_⟩ := (cut y).mp yd
      exact nonempty ⟨i,ib⟩
    obtain ⟨p,pb,hp⟩ := O.unpack bb bn
    obtain ⟨a,_,c⟩ := first_row zf empty hp.graph
    obtain ⟨γ,s⟩ := hp.graph.2.1
    have ord : M.IsOrdinal δ := KP.ordinal_of_transitive_l (ZF.modelsKP zf)
      (fun x hx => (empty x hx).elim) (fun x hx => (empty x hx).elim)
    exact (reserved_iff pb).mpr ⟨ordinal_down_l (ZF.modelsKP zf) ord
      (ok.params.lambda.1.mem hp.graph.1) (fun x hx => (empty x hx).elim) s.predecessor_mem,
      fun x => ⟨a x,c x⟩⟩

theorem next (ib : M.mem β d.θ) (bb : M.mem b B) (bn : b ≠ d.z)
    (dense : Dense_d M B R d.z (fun v => Entry_d M β v D) b) :
    ∃ v, Step (pairs Z) B R d.z b D F v := by
  obtain ⟨w,wb,low,blank⟩ := rs.bound O ok (ok.params.theta.1.transitive β ib) bb bn
  obtain ⟨v,vw,hit⟩ := dense w wb
  refine ⟨v,below_trans_l O.order bb vw wb,?_,β,rs.1.2.2,hit,?_⟩
  · intro j x jx
    exact (below_trans_l O.order (rs.read jx).1.1 vw (low j x jx)).2.2
  · intro δ cut
    obtain ⟨p,pw,_⟩ := O.unpack wb.1 wb.2.1
    obtain ⟨q,qv,_⟩ := O.unpack vw.1 vw.2.1
    exact (reserved_iff qv).mpr (((reserved_iff pw).mp (blank δ cut)).keep (O.le ok qv pw vw.2.2))

end History

theorem history (O : Stage (pairs Z) d H α B R) (ok : d.Valid Z)
    (bb : M.mem b B) (bn : b ≠ d.z)
    (dense : ∀ i, M.mem i d.θ → Dense_d M B R d.z (fun v => Entry_d M i v D) b) :
    ∃ F, History Z B R d.z b D F d.θ := by
  let env := ((((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push d.z).push b).push D
  let φ : BinarySchema 5 :=
    {code := closedₛ (step_m kpair_convention_l (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest)}
  have sat g v : φ.denote env g v ↔ Step (pairs Z) B R d.z b D g v :=
    readₛ step_sat_l (pairs Z) Z.1 ..
  have convert {β F} (rs : M.IsRecursiveSequence (pairs Z) (φ.denote env) F β) :
      History Z B R d.z b D F β := by
    refine ⟨rs.1,fun i ib v iv => ?_⟩
    obtain ⟨g,rest,step⟩ := rs.2 i ib v iv
    exact ⟨g,rest,(sat g v).mp step⟩
  obtain ⟨F,rs⟩ := ZFC.transfinite_dependent_choice_l (pairs Z) Z ok.params.omega
    ok.params.theta.1 φ env (by
      intro i g it rs
      obtain ⟨v,step⟩ := (convert rs).next O ok it bb bn (dense i it)
      exact ⟨v,(sat g v).mpr step⟩)
  exact ⟨F,convert rs⟩

/-- The ground model meets θ dense open sets below any positive condition.
Neither the name table nor its earlier-stage typing is restricted here. -/
theorem distributive (O : Stage (pairs Z) d H α B R) (ok : d.Valid Z) :
    Distributive_d (M := M) B R d.z d.θ := by
  intro D b dense lower bb bn
  obtain ⟨F,rs⟩ := history O ok bb bn dense
  obtain ⟨w,wb,low,_⟩ := rs.bound O ok (fun _ => id) bb bn
  refine ⟨w,wb,fun i it => ?_⟩
  obtain ⟨v,iv⟩ := (rs.1.2.2 i).mp it
  exact lower i it v w (rs.read iv).1.1 (low i v iv) (rs.read iv).2.1

end Erdos739.Direct.Fusion
