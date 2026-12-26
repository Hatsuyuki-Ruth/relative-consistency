module

public import Erdos739.FusionClub

@[expose] public section

/-! # The graph union and its last vertex

All three relations are exact unions. At every old vertex end extension
fixes its rows, so all nonempty tests keep their entire original data. -/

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

structure GraphUnion (F δ : M.Domain) (t : Q.State M) : Prop where
  len : M.SuccessorOf t.length δ
  edges : Collected F (fun p => p.graph.graph) t.graph
  labels : Collected F (fun p => p.graph.labels) t.labels
  records : Collected F (fun p => p.graph.records) t.records

theorem Chain.graph_union (h : Chain Z d H α F β) (ok : d.Valid Z) (δ : M.Domain) :
    ∃ t, GraphUnion F δ t := by
  obtain ⟨A,e,_⟩ := h.edges ok
  obtain ⟨P,l,_⟩ := h.labels ok
  obtain ⟨D,r,_⟩ := h.records ok
  obtain ⟨σ,s⟩ := KP.exists_successor (ZF.modelsKP (ZFC.models_zf_l Z)) δ
  exact ⟨⟨σ,A,P,D⟩,s,e,l,r⟩

namespace GraphUnion
variable {t : Q.State M} (un : GraphUnion F δ t) (h : Chain Z d H α F β)
  (ok : d.Valid Z) (dl : M.mem δ d.L) (cut : CutPoint F β δ)
include un h cut

theorem extends_term (cp : Along F p) : t.Extends (pairs Z) p.graph := by
  refine ⟨fun x hx => (un.len x).mpr (.inl (h.subset cut cp x hx)),fun y yp => ⟨?_,?_,?_⟩⟩
  · intro x
    refine un.edges.entry.trans ⟨?_,fun e => ⟨p,cp,e⟩⟩
    rintro ⟨q,cq,xy⟩
    obtain ⟨s,_,sp,sq⟩ := h.directed cp cq
    have yq := ((h.valid cq).graph.ladders.1 x y xy).1
    exact ((sp.1.2 y yp).1 x).mp (((sq.1.2 y yq).1 x).mpr xy)
  · intro b
    refine un.labels.entry.trans ⟨?_,fun e => ⟨p,cp,e⟩⟩
    rintro ⟨q,cq,yb⟩
    obtain ⟨s,_,sp,sq⟩ := h.directed cp cq
    have top := (h.valid cq).graph.tops
    obtain ⟨x,xy⟩ := top.2.2.2.1 y b yb
    have yq := (top.ladders.1 x y xy).1
    exact ((sp.1.2 y yp).2.1 b).mp (((sq.1.2 y yq).2.1 b).mpr yb)
  · intro x
    refine un.records.entry.trans ⟨?_,fun e => ⟨p,cp,e⟩⟩
    rintro ⟨q,cq,xy⟩
    obtain ⟨s,_,sp,sq⟩ := h.directed cp cq
    have yq := ((h.valid cq).graph.recs.2 y ⟨x,xy⟩).1
    exact ((sp.1.2 y yp).2.2 x).mp (((sq.1.2 y yq).2.2 x).mpr xy)

theorem edge_below (e : Entry_d M x y t.graph) : M.mem y δ := by
  obtain ⟨p,cp,xy⟩ := un.edges.entry.mp e
  exact h.subset cut cp _ ((h.valid cp).graph.ladders.1 x y xy).1

theorem record_below (e : Entry_d M x y t.records) : M.mem y δ := by
  obtain ⟨p,cp,xy⟩ := un.records.entry.mp e
  exact h.subset cut cp _ ((h.valid cp).graph.recs.2 y ⟨x,xy⟩).1

theorem blank (K T : M.Domain) : Blank (State.mk t K T) δ := by
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) δ
  exact ⟨un.len.predecessor_mem,fun _ => ⟨fun e => irr (un.edge_below h cut e),
    fun e => irr (un.record_below h cut e)⟩⟩

include ok

theorem tops : Q.Tops (pairs Z) d.θ t.length t.graph t.labels t.records := by
  have zf := ZFC.models_zf_l Z
  refine ⟨un.edges.rel (fun _ cp => (h.valid cp).graph.tops.1),?_,
    ⟨un.labels.rel (fun _ cp => (h.valid cp).graph.tops.2.2.1.1),?_⟩,?_,?_⟩
  · intro x y xy
    obtain ⟨p,cp,e⟩ := un.edges.entry.mp xy
    obtain ⟨yp,lt,b,bx,yb⟩ := (h.valid cp).graph.ladders.1 x y e
    exact ⟨(un.extends_term h cut cp).1 _ yp,lt,b,bx,un.labels.entry.mpr ⟨p,cp,yb⟩⟩
  · intro y b c yb yc
    obtain ⟨p,cp,e⟩ := un.labels.entry.mp yb
    have hp := (h.valid cp).graph
    have yp := (hp.tops.label (ok.params.lambda.1.mem hp.1) e).1
    exact hp.tops.2.2.1.2 y b c e
      ((((un.extends_term h cut cp).2 y yp).2.1 c).mp yc)
  · intro y b yb
    obtain ⟨p,cp,e⟩ := un.labels.entry.mp yb
    obtain ⟨x,xy⟩ := (h.valid cp).graph.tops.2.2.2.1 y b e
    exact ⟨x,un.edges.entry.mpr ⟨p,cp,xy⟩⟩
  · rintro y ⟨x,xy⟩
    obtain ⟨p,cp,e⟩ := un.edges.entry.mp xy
    have hp := (h.valid cp).graph
    have le := un.extends_term h cut cp
    have yp := (hp.ladders.1 x y e).1
    obtain ⟨cf,seq⟩ := hp.tops.2.2.2.2 y ⟨x,e⟩
    exact ⟨cf,le.keep zf (ok.params.lambda.1.mem hp.1) yp (le.2 y yp).1 seq⟩

theorem recs : Q.Records (pairs Z) d.ω d.θ t.length t.labels t.records := by
  refine ⟨un.records.rel (fun _ cp => (h.valid cp).graph.recs.1),?_⟩
  rintro y ⟨x,xy⟩
  obtain ⟨p,cp,e⟩ := un.records.entry.mp xy
  have hp := (h.valid cp).graph
  have le := un.extends_term h cut cp
  obtain ⟨yp,cf,κ,kt,seq⟩ := hp.recs.2 y ⟨x,e⟩
  exact ⟨le.1 _ yp,cf,κ,kt,le.keep (ZFC.models_zf_l Z) (ok.params.lambda.1.mem hp.1)
    yp (le.2 y yp).2.2 seq⟩

include dl

theorem marks : Q.Marks (pairs Z) d.θ t.length t.graph t.records := by
  intro η ht cf empty
  rcases (un.len η).mp ht with ed | eq
  · obtain ⟨p,cp,ep⟩ := (h.cut_iff cut η).mp ed
    have hp := (h.valid cp).graph
    have le := un.extends_term h cut cp
    obtain ⟨C,club,avoid⟩ := hp.marks η ep cf
      (fun ⟨x,e⟩ => empty ⟨x,un.edges.entry.mpr ⟨p,cp,e⟩⟩)
    refine ⟨C,club,fun a ac ⟨x,e⟩ => ?_⟩
    have ap := (ok.params.lambda.1.mem hp.1).transitive η ep a (club.1.1 a ac)
    exact avoid a ac ⟨x,((le.2 a ap).2.2 x).mp e⟩
  · have e := Z.1.eq_of_same_members η δ eq
    subst η
    obtain ⟨_,seq⟩ := cf.2.1
    obtain ⟨C,club,safe⟩ := h.mark_club ok dl cut seq.isLimitOrdinal
    refine ⟨C,club,fun a ac ⟨x,xa⟩ => ?_⟩
    obtain ⟨p,cp,blank⟩ := safe a ac
    exact (blank.2 x).2 ((((un.extends_term h cut cp).2 a blank.1).2.2 x).mp xa)

theorem valid : t.Valid (pairs Z) d.ω d.θ d.L :=
  ⟨Q.succ_lt (ZFC.models_zf_l Z) (Q.length_limit ok.params) dl un.len,⟨δ,un.len⟩,
    un.tops h ok cut,un.recs h ok cut,un.marks h ok dl cut⟩

end GraphUnion

end Erdos739.Direct.Fusion
