module

public import Erdos739.PrepTags
public import YesMetaZFC.Model.Forcing.CCC.Bounds

@[expose] public section

/-! # The λ-chain condition from the same thinning argument -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel
variable {ω θ L E B R z : M.Domain} {Z : M.Models ZFC}
  (O : ProductOrder (pairs Z) ω θ L E B R z) (params : Parameters (pairs Z) ω θ L E)
  (thin : Thinning (pairs Z) ω θ L E)

include O params thin

/-- Add the index itself to the support and use constant functions as
tags. Compatibility of two of the resulting conditions implies
compatibility of the original two. -/
theorem no_large_antichain {A f} (anti : Antichain_d M B R z A)
    (inj : M.IsSetInjectionFromTo (pairs Z) f L A) : False := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct zf I θ θ
  obtain ⟨Y,hY⟩ := ZF.exists_powerSet zf P
  obtain ⟨V,hV⟩ := triple_space zf B θ Y
  obtainₛ U, both := ⟪L ∪ V⟫
  obtainₛ S, rel, spec := ⟪α, v ∈ U | ∃ x k t p, Triple(v,x,k,t) ∧
    entry_sat_l(α,p,f) ∧ Below_d(B,R,z,x,p)⟫ using I
  have total : ∀ α, M.mem α L → ∃ s k t, Tagged I ω θ L E S α s k t := by
    intro i hi
    obtain ⟨p,hp,ip⟩ := inj.1.2.2 i hi
    obtain ⟨s,sp,hs⟩ := O.unpack (anti.1 p hp).1 (anti.1 p hp).2
    obtain ⟨u,hu,us,iu,_⟩ := State.add_index zf params hs hi
    obtain ⟨x,ux⟩ := u.code_exists zf
    have xp := O.below ux hu sp hs us
    obtain ⟨k,hk⟩ := (params.limit zf).2.1
    obtain ⟨t,fn,_⟩ := ZF.exists_constantFunction (source := u.height) zf I hk
    have ty : M.mem t Y := by
      apply (hY t).mpr
      intro r hr
      obtain ⟨j,c,rc⟩ := fn.1.1 r hr
      have jc : M.PairMember I j c t := ⟨r,rc,hr⟩
      exact (hP r).mpr ⟨j,params.theta.1.transitive _ hu.1 _ (fn.input_mem_of_pairMember jc),
        c,fn.output_mem_of_pairMember jc,rc⟩
    obtain ⟨v,code⟩ := Triple.exists zf x k t
    have hv := (hV v).mpr ⟨x,xp.1,k,hk,t,ty,code⟩
    exact ⟨u,k,t,hu,iu,hk,fn,x,v,ux,code,
      (spec i v).mpr ⟨(both _).mpr (.inl hi),(both _).mpr (.inr hv),x,k,t,p,code,ip,xp⟩⟩
  obtain ⟨i,j,s,u,k,t,ne,⟨hs,_,_,_,x,v,sx,cv,iv⟩,⟨hu,_,_,_,y,w,uy,cw,jw⟩,align,_⟩ :=
    thin S total
  obtain ⟨_,_,_,_,_,p,code,ip,xp⟩ := (spec i v).mp iv
  obtain ⟨_,_,_,_,_,q,code',jq,yq⟩ := (spec j w).mp jw
  obtain ⟨rfl,rfl,rfl⟩ := Triple.unique cv code
  obtain ⟨rfl,rfl,rfl⟩ := Triple.unique cw code'
  obtain ⟨r,rx,ry⟩ := O.compatible zf params sx hs uy hu align
  have hp := inj.1.output_mem_of_pairMember ip
  have hq := inj.1.output_mem_of_pairMember jq
  have rp := below_trans_l O.order (anti.1 p hp).1 rx xp
  have rq := below_trans_l O.order (anti.1 q hq).1 ry yq
  have eq := anti.2 p q hp hq ⟨r,rp,rq.2.2⟩
  exact ne (inj.2 i j p ip (eq.symm ▸ jq))

/-- Here the bound argument of `Ccc_d` is θ. Thus every internal
antichain has size at most ℵ₁, the λ-chain condition for λ = θ⁺. -/
theorem chain_condition : Ccc_d M (pairs Z) θ B R z := by
  intro A anti
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨κ,card,size⟩ := ZFC.cardinal_rep_l I Z A
  have small : M.mem κ L := by
    obtain ⟨g,hg⟩ := size
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) card.1 params.lambda.1 with eq | lt | gt
    · subst κ
      exact (no_large_antichain O params thin anti hg.1).elim
    · exact lt
    · obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection zf I (card.1.transitive _ gt)
      obtain ⟨v,hv⟩ := ZF.exists_compositionInjection zf I hf hg.1
      exact (no_large_antichain O params thin anti hv).elim
  obtain ⟨k,hk⟩ := (params.lambda.2 κ card.1).mp small
  obtain ⟨f,hf⟩ := size.symm zf I
  exact ZF.exists_compositionInjection zf I hf.1 hk

end Erdos739.Prep
