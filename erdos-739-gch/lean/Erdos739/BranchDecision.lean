module

public import Erdos739.Branch

@[expose] public section

/-! # Deciding the last colour

The extra strengthening to decide h(y) can add columns and extend the
graph. End extension preserves the whole earlier neighbourhood at y.
The two check bases for the proposed colouring and the earlier names
need not coincide. -/

namespace Erdos739.Direct
open Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}
variable {Λ ρ W₀ : M.Domain}

theorem AtVertex.entries {q : State M}
    (answers : AtVertex setup B R π y f u p q)
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (oa : M.IsOrdinal α) (le : M.MemberSubset α Λ)
    (idx : Indexed Z B setup.z setup.N π slots) (lab : Labelling (pairs Z) α setup.θ π)
    (bb : M.mem b B) (pb : Below_d M B R setup.z p b)
    (qp : q.Code p) (vp : Below_d M B R setup.z v p) :
    Entries (pairs Z) B R setup.z b slots f u y v := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨db,_,top⟩ := base.top O
  intro j F σ slot
  obtain ⟨ξ,e,xs,tab⟩ := idx.read slot
  have xa := (lab.2.1 ξ j e).1
  have name := names.name tower O oa le xa xs
  constructor
  · intro c jc
    have occ := (tab.table.occurs pb.1 pb.2.1 qp).mpr ((answers ξ j e).1 c jc)
    exact (O.column_order base.toValid xa tab.table).keep p pb.1 pb.2.1 v vp y c occ
  · intro k jk
    have val := (answers ξ j e).2 σ k xs jk
    have ch := change_base O.order zf db bb ⟨pb.1,pb.2.1,top p pb.1⟩ pb name val
    exact keep_entry O.order zf bb name pb.1 vp ch

theorem Branches.realize
    (branches : Branches Z setup B R b τ P π tags J D root γ y)
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (oa : M.IsOrdinal α) (le : M.MemberSubset α Λ)
    (graph : GraphTables M B setup.z T S)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (map : Prep.Certified M B R setup.z b start τ setup.L setup.θ) :
    PerProfile (pairs Z) B R setup.z b τ T S P setup.L setup.θ slots tags J D root γ y := by
  have zf := ZFC.models_zf_l Z
  intro a al f af
  obtain ⟨u,p,q,hu,pr,qp,yg,answers,selected⟩ := branches a al f af
  obtain ⟨s,sp,hs⟩ := O.unpack pr.1 pr.2.1
  have eq := qp.unique sp
  subst s
  have len := base.params.lambda.1.mem hs.graph.1
  have yl := (hs.graph.tops.label len yg).1
  have ps := below_trans_l O.order map.below.1 pr data.below
  obtain ⟨X,Y,cx,cy,fn⟩ := map.typed
  obtain ⟨v,vp,k,kt,yk⟩ := old_value_dense_l O.order zf fn map.base map.below cx cy
    (base.params.lambda.1.transitive _ hs.graph.1 y yl) p ps
  obtain ⟨w,wv,_⟩ := O.unpack vp.1 vp.2.1
  have ext := (O.le base.toValid wv qp vp.2.2).1.2 y yl
  obtain ⟨edge,label⟩ := graph v vp.1 vp.2.1 w wv
  have entries := answers.entries O base tower names oa le data.indexed data.label map.base
    (below_trans_l O.order map.base ps map.below) qp vp
  refine ⟨u,k,hu,kt,v,below_trans_l O.order data.below.1 vp pr,(label y γ).mpr
    ((ext.2.1 γ).mpr yg),entry_iff_value.mpr yk,entries,?_⟩
  intro r valid elig m mt tag i it di sched
  obtain ⟨t,e,ty,eb,pe,tk⟩ := selected r valid elig m mt tag i it di sched
  exact ⟨t,(edge t y).mpr ((ext.1 t).mpr ty),keep_entry O.order zf map.base map.name eb
    (below_trans_l O.order eb vp pe) tk⟩

end Erdos739.Direct
