module

public import Erdos739.DirectData

@[expose] public section

/-! # Locality of (4) and restriction of direct conditions -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}

theorem Preserves.below (h : Preserves I α T W) (ξ : M.Domain) :
    PreservesBelow I α ξ T W := fun i _ => h i

theorem PreservesBelow.trans (h : PreservesBelow I α ξ T W)
    (k : PreservesBelow I β ξ W J) (ab : M.MemberSubset α β) :
    PreservesBelow I α ξ T J := by
  intro i hi f hf
  obtain ⟨g,ig,fg⟩ := h i hi f hf
  obtain ⟨v,iv,gv⟩ := k i hi g ig
  refine ⟨v,iv,fg.1,fun x c => ?_⟩
  exact ⟨fun xc =>
    let a := (fg.2 x c).mp xc
    ⟨a.1,((gv.2 x c).mp a.2).2⟩,
    fun xc => (fg.2 x c).mpr ⟨xc.1,(gv.2 x c).mpr ⟨ab x xc.1,xc.2⟩⟩⟩

theorem PreservesBelow.mono (h : PreservesBelow I α β T W) (sub : M.MemberSubset ξ β) :
    PreservesBelow I α ξ T W := fun i hi => h i (sub i hi)

theorem self_rest (fn : M.IsSetFunctionFromTo I f α x) : M.IsRestrictionOf I f f α :=
  ⟨fn.1.1,fun _ _ => ⟨fun e => ⟨fn.input_mem_of_pairMember e,e⟩,And.right⟩⟩

namespace State
variable (hp : Valid I d H α p)

theorem Valid.graph (h : Valid I d H α p) : p.graph.Valid I d.ω d.θ d.L := h.1
theorem Valid.sub (h : Valid I d H α p) : M.MemberSubset p.support α := h.2.1
theorem Valid.small (h : Valid I d H α p) : M.CardinalLessOrEqual I p.support d.θ := h.2.2.1
theorem Valid.family (h : Valid I d H α p) :
    Family I d.ω d.E p.graph.length p.graph.records p.support p.table := h.2.2.2.1
theorem Valid.rule (h : Valid I d H α p) : p.Respects I d H := h.2.2.2.2
theorem Valid.idx (h : Valid I d H α p) (e : M.PairMember I ξ f p.table) :
    M.mem ξ α := h.sub ξ ((h.family.2.1 ξ).mpr ⟨f,e⟩)

theorem Valid.incl (h : Valid I d H α p) (ab : M.MemberSubset α β) : Valid I d H β p :=
  ⟨h.graph,fun i hi => ab i (h.sub i hi),h.small,h.family,h.rule⟩

theorem Valid.refl (h : Valid I d H α p) : p.Extends I p :=
  ⟨Q.State.Extends.refl I p.graph,
    fun i f e => ⟨f,e,self_rest (h.family.2.2 i f e).1⟩⟩

theorem Extends.trans (h : r.Extends I q) (k : q.Extends I p) : r.Extends I p :=
  ⟨h.1.trans k.1,Preserves.trans k.1.1 k.2 h.2⟩

theorem Extends.support (h : q.Extends I p) (old : Valid I d H α p) (new : Valid I d H β q) :
    M.MemberSubset p.support q.support := Preserves.sub old.family new.family h.2

/-- The raw cone below a cut of p. We need no membership assumption
about the stage order still to be constructed. -/
def Cone (I : 𝒞.Interpretation M) (ξ : M.Domain) (p : State M) (v : M.Domain) : Prop :=
  BelowCut I ξ p.graph.length p.graph.graph p.graph.labels p.graph.records p.table v

theorem Cone.weaken (h : q.Cone I ξ v) (graph : q.graph.Extends I p.graph)
    (keep : PreservesBelow I p.graph.length ξ p.table q.table) : p.Cone I ξ v := by
  obtain ⟨σ,F,S,G,K,T,code,le,rest⟩ := h
  have up : Q.State.Extends I ⟨σ,F,S,G⟩ q.graph := le
  exact ⟨σ,F,S,G,K,T,code,up.trans graph,keep.trans rest graph.1⟩

theorem Cut.before (cut : p.Cut I β q) (h : Valid I d H α p) :
    PreservesBelow I p.graph.length β p.table q.table :=
  fun i ib f e => ⟨f,(cut.2.2 i f).mpr ⟨ib,e⟩,self_rest (h.family.2.2 i f e).1⟩

theorem Cut.to_old (cut : p.Cut I β q) (h : Valid I d H α p) : p.Extends I q := by
  obtain ⟨eq,rest⟩ := cut
  refine ⟨eq ▸ Q.State.Extends.refl I p.graph,fun i f hf => ?_⟩
  have e := ((rest.2 i f).mp hf).2
  exact ⟨f,e,eq ▸ self_rest (h.family.2.2 i f e).1⟩

theorem Cut.unique (e : Extensional M) (a : p.Cut I β q) (c : p.Cut I β r)
    (hq : Valid I d H β q) (hr : Valid I d H β r) : q = r := by
  have gt := a.1.symm.trans c.1
  have tt := a.2.eq e c.2
  have st := hq.family.2.1.eq e (tt.symm ▸ hr.family.2.1)
  cases q
  cases r
  cases gt
  cases tt
  cases st
  rfl

theorem Cut.compose (a : p.Cut I β q) (c : q.Cut I γ r) (gb : M.MemberSubset γ β) :
    p.Cut I γ r := by
  refine ⟨a.1.trans c.1,c.2.1,fun i f => ?_⟩
  rw [c.2.2 i f,a.2.2 i f]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,gb i h.1,h.2⟩⟩

theorem Cut.mono (a : p.Cut I β q) (c : r.Cut I β s) (h : r.Extends I p) : s.Extends I q := by
  constructor
  · rw [← c.1,← a.1]
    exact h.1
  · intro i f e
    obtain ⟨ib,if'⟩ := (a.2.2 i f).mp e
    obtain ⟨g,ig,rest⟩ := h.2 i f if'
    exact ⟨g,(c.2.2 i g).mpr ⟨ib,ig⟩,a.1 ▸ rest⟩

theorem Valid.self_cut (h : Valid I d H α p) : p.Cut I α p :=
  ⟨rfl,h.family.1.1,fun _ _ => ⟨fun e => ⟨h.idx e,e⟩,And.right⟩⟩

/-- A restriction inherits every required earlier decision. -/
theorem Valid.restrict (Z : M.Models ZF) (h : Valid I d H α p) (ob : M.IsOrdinal β) :
    ∃ q : State M, Valid I d H β q ∧ p.Cut I β q := by
  obtainₛ J, inJ := ⟪i ∈ p.support | i ∈ β⟫
  obtain ⟨W,rest⟩ := ZF.exists_restriction Z I p.table β
  let q : State M := ⟨p.graph,J,W⟩
  have cut : p.Cut I β q := ⟨rfl,rest⟩
  have dom : M.IsDomainOf I J W := by
    intro i
    refine (inJ i).trans ⟨fun e => ?_,?_⟩
    · obtain ⟨f,hf⟩ := (h.family.2.1 i).mp e.1
      exact ⟨f,(rest.2 i f).mpr ⟨e.2,hf⟩⟩
    · rintro ⟨f,if'⟩
      obtain ⟨ib,hf⟩ := (rest.2 i f).mp if'
      exact ⟨(h.family.2.1 i).mpr ⟨f,hf⟩,ib⟩
  refine ⟨q,⟨h.graph,fun i hi => ((inJ i).mp hi).2,
    Prep.restrict_bound Z (fun i hi => ((inJ i).mp hi).1) h.small,
    ⟨rest.isSetFunction h.family.1,dom,fun i f if' =>
      h.family.2.2 i f ((rest.2 i f).mp if').2⟩,?_⟩,cut⟩
  intro i f if' x y xy same B R τ stage name v vb vn cone
  obtain ⟨ib,hf⟩ := (rest.2 i f).mp if'
  have hv : q.Cone I i v := cone
  exact h.rule i f hf x y xy same B R τ stage name v vb vn
    (hv.weaken (p := p) (Q.State.Extends.refl I p.graph)
      ((cut.before h).mono (ob.transitive i ib)))

end State
end Erdos739.Direct
