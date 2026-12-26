module

public import Erdos739.PrepSizes

@[expose] public section

/-! # For fixed β < λ there are at most θ patterns -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

variable {ω θ L E : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (ch : ∀ P, M.IsPowerSetOf P ω → M.CardinalLessOrEqual (pairs Z) P θ)

include params ch

theorem pattern_bound {β} (bl : M.mem β L) :
    ∃ K, M.CardinalLessOrEqual (pairs Z) K θ ∧
      ∀ S i s k t key, Tagged (pairs Z) ω θ L E S i s k t →
        HasPattern (pairs Z) β E i s k t key → M.mem key K := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have self : M.CardinalLessOrEqual I θ θ := ZF.exists_inclusionInjection zf I (fun _ => id)
  have bs := (params.lambda.2 β (params.lambda.1.mem bl)).mp bl
  obtain ⟨P,square⟩ := ZF.exists_cartesianProduct zf I θ θ
  obtain ⟨G,gs,graphs⟩ := countable_subsets params ch (params.product square self self)
  obtain ⟨Y,ys,sets⟩ := countable_subsets params ch gs
  obtain ⟨B,smallB,box⟩ := params.triples bs self self
  obtain ⟨Q,qs,cuts⟩ := countable_subsets params ch smallB
  obtain ⟨C,smallC,cube⟩ := params.triples self self self
  obtain ⟨V,vs,tris⟩ := countable_subsets params ch smallC
  obtain ⟨U,us,profiles⟩ := params.triples self ys qs
  obtain ⟨W,ws,tags⟩ := params.triples gs self gs
  obtain ⟨H,guesses⟩ := ZF.exists_cartesianProduct zf I θ V
  obtain ⟨T,states⟩ := ZF.exists_cartesianProduct zf I U H
  obtain ⟨K,keys⟩ := ZF.exists_cartesianProduct zf I T W
  have small := params.product keys (params.product states us (params.product guesses self vs)) ws
  refine ⟨K,small,fun S i s k t key tag pattern => ?_⟩
  obtain ⟨hs,_,hk,ht,_⟩ := tag
  obtain ⟨R,A,g,v,w,code,⟨x,y,vxy,hx,hy⟩,hw,rows,root,row⟩ := pattern
  have tg := params.graph_small square hs.1 (fun _ => id) ht
  have gg := params.graph_small square hs.1 params.even_sub row.1
  have wW := (tags w).mpr ⟨g,graphs g gg.1 gg.2,k,hk,t,graphs t tg.1 tg.2,hw⟩
  have rY : M.mem R Y := by
    apply sets R _ (row_set_small hs.rect hs.2.2.1 rows)
    intro f hf
    obtain ⟨_,_,read⟩ := (rows f).mp hf
    have fg := params.graph_small square hs.1 params.even_sub read.1
    exact graphs f fg.1 fg.2
  have aQ : M.mem A Q := by
    have sub : M.MemberSubset A s.rows := fun u hu => ((root u).mp hu).1
    apply cuts A _ (restrict_bound zf sub (params.rectangle_small hs.1 hs.2.2.1 hs.rect))
    intro u hu
    obtain ⟨ur,b,hb,j,c,bc⟩ := (root u).mp hu
    obtain ⟨_,hj,hc⟩ := hs.rect.bounds (a := b) (j := j) (c := c) ⟨u,ur,bc⟩
    exact (box u).mpr ⟨b,hb,j,params.theta.1.transitive _ hs.1 j hj,c,params.even_sub c hc,bc⟩
  have dV : M.mem s.guesses V := by
    apply tris s.guesses _ (params.guesses_small hs.len hs.tri)
    intro u hu
    obtain ⟨a,ha,j,hj,c,hc,tr⟩ := hs.tri.1 u hu
    have at' := params.theta.1.transitive _ hs.len a ha
    have sub := params.theta.1.transitive _ at'
    exact (cube u).mpr ⟨a,at',j,sub _ hj,c,sub _ hc,tr⟩
  have xU := (profiles x).mpr ⟨s.height,hs.1,R,rY,A,aQ,hx⟩
  have yH := (guesses y).mpr ⟨s.length,hs.len,s.guesses,dV,hy⟩
  exact (keys key).mpr ⟨v,(states v).mpr ⟨x,xU,y,yH,vxy⟩,w,wW,code⟩

end Erdos739.Prep
