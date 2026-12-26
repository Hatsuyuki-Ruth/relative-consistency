module

public import Erdos739.QColours

@[expose] public section

/-! # Lemma 3(iii). A local check for omission and its persistence -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {Z : M.Models ZFC} {E f α β : M.Domain}
  (params : Prep.Parameters (pairs Z) ω θ L E)

include params in
/-- One least witness for every colour in the image gives a bounded set
of witnesses, chosen inside M. -/
theorem capture (fn : M.IsSetFunctionFromTo (pairs Z) f α ω)
    (cf : M.IsCofinality (pairs Z) θ y) (sub : M.MemberSubset U y) :
    ∃ β, M.mem β y ∧ ∀ x, M.mem x U → ∀ c, M.PairMember (pairs Z) x c f →
      ∃ a, M.mem a U ∧ M.mem a β ∧ M.PairMember (pairs Z) a c f := by
  let J := pairs Z
  have zf := ZFC.models_zf_l Z
  have k := ZF.modelsKP zf
  obtain ⟨_,seq⟩ := cf.2.1
  have oy := seq.isLimitOrdinal.1
  obtainₛ X, colours := ⟪c ∈ ω | ∃ x ∈ U, pairIn(x,c,f)⟫ using J
  obtainₛ Y, im, g, gf, read := ⟪c ∈ X ↦ x | x ∈ U ∧ pairIn(x,c,f) ∧
    ∀ a ∈ x, a ∈ U → ¬ pairIn(a,c,f)⟫ using J
  case total =>
    intro c cx
    obtain ⟨_,x,xu,xc⟩ := (colours c).mp cx
    obtainₛ W, spec := ⟪v ∈ U | pairIn(v,c,f)⟫ using J
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d k
      (show ∃ a, M.mem a W from ⟨x,(spec x).mpr ⟨xu,xc⟩⟩)
    exact ⟨v, ((spec v).mp hv).1, ((spec v).mp hv).2, fun a av au ac =>
      least a ((spec a).mpr ⟨au,ac⟩) av⟩
  case unique =>
    rintro c _ x v ⟨xu,xc,mx⟩ ⟨vu,vc,mv⟩
    rcases oy.compare_eq_l Z.1 (sub x xu) (sub v vu) with eq | xv | vx
    · exact eq
    · exact (mv x xv xu xc).elim
    · exact (mx v vx vu vc).elim
  have small := ZFC.surjection_bound_l J Z gf (by
    intro v hv
    obtain ⟨c,cx,e⟩ := (im v).mp hv
    exact ⟨c,cx,(read c v).mpr ⟨cx,e⟩⟩)
  have ysub : M.MemberSubset Y y := by
    intro v hv
    obtain ⟨_,_,vu,_⟩ := (im v).mp hv
    exact sub v vu
  have xs : M.MemberSubset X ω := fun c cx => ((colours c).mp cx).1
  obtain ⟨b,by',bd⟩ := Prep.strict_bound cf ysub (params.omega_lt zf)
    (Prep.compose_bound zf small (ZF.exists_inclusionInjection zf J xs))
  refine ⟨b,by',fun x xu c xc => ?_⟩
  have cx := (colours c).mpr ⟨fn.output_mem_of_pairMember xc,x,xu,xc⟩
  obtain ⟨a,ay,ca⟩ := gf.2.2 c cx
  obtain ⟨_,au,ac,_⟩ := (read c a).mp ca
  exact ⟨a,au,bd a ay,ac⟩

/-- A first failure at a limit forces the test to be cofinal there.
Otherwise the bounded part was already covered at a smaller cut. -/
theorem first_failure (zf : M.Models ZF) (lim : M.IsLimitOrdinal δ)
    (early : ∀ β, M.mem β δ → Omits I ω E f β U) (bad : ¬ Omits I ω E f δ U) :
    Oc_acc_d U δ := by
  have unb (β) (bd : M.mem β δ) : ∃ x, M.mem x δ ∧ M.mem β x ∧ M.mem x U := by
    apply Classical.byContradiction
    intro no
    obtain ⟨s,hs⟩ := KP.exists_successor (ZF.modelsKP zf) β
    apply bad
    apply (early s (succ_lt zf lim bd hs)).transfer
    intro x xu xd c xc
    refine ⟨x,xu,?_,xc⟩
    rcases lim.1.compare_eq_l zf.1 xd bd with eq | xb | bx
    · exact eq.symm ▸ hs.predecessor_mem
    · exact (hs x).mpr (.inl xb)
    · exact (no ⟨x,xd,bx,xu⟩).elim
  obtain ⟨β,bd⟩ := lim.2.1
  obtain ⟨x,xd,_,xu⟩ := unb β bd
  exact ⟨⟨x,xd,xu⟩,unb⟩

include params

/-- The successor hypothesis keeps a new proper accumulation point
strictly below α, where the old record check applies. -/
theorem State.Valid.omits_iff (h : Valid (pairs Z) ω θ L p)
    (oa : M.IsOrdinal α) (s : M.SuccessorOf α β)
    (fn : M.IsSetFunctionFromTo (pairs Z) f α ω) :
    OmitsTests (pairs Z) ω E f α p.graph p.records ↔ OmitsRecords (pairs Z) ω E f α p.records := by
  let J := pairs Z
  have zf := ZFC.models_zf_l Z
  have k := ZF.modelsKP zf
  refine ⟨fun all t _ V row => all t V (.inr row), fun records y U u => ?_⟩
  have co := (h.test zf u).2.1
  apply Classical.byContradiction
  intro fail
  obtainₛ W, ins := ⟪α ∪ {α}⟫
  obtainₛ D, spec := ⟪v ∈ W | ¬ Omits(ω,E,f,v,U)⟫ using J
  obtain ⟨δ,hd,least⟩ := KP.mem_minimal_exists_d k (show ∃ a, M.mem a D from
    ⟨α, (spec α).mpr ⟨(ins α).mpr (.inr rfl),fail⟩⟩)
  obtain ⟨dw,bad⟩ := (spec δ).mp hd
  have da := (ins δ).mp dw
  have od : M.IsOrdinal δ := da.elim oa.mem fun eq => eq.symm ▸ oa
  have sub : M.MemberSubset δ α := da.elim (fun lt => oa.transitive δ lt) fun eq => eq ▸ fun _ => id
  have early v (vd : M.mem v δ) : Omits J ω E f v U := Classical.byContradiction
    fun no => least v ((spec v).mpr ⟨(ins v).mpr (.inl (sub v vd)), no⟩) vd
  rcases od.classify Z.1 with empty | ⟨a,_,sa⟩ | lim
  · apply bad
    intro n nw
    obtain ⟨c,cw,nc,odd⟩ := odd_above zf params nw
    exact ⟨c,cw,nc,odd,fun x _ xd => (empty x xd).elim⟩
  · exact bad ((early a sa.predecessor_mem).successor zf params.omega fn
      (sub a sa.predecessor_mem) sa)
  have acc := first_failure zf lim early bad
  have inside := da.resolve_right fun eq => Oc_acc_d.not_successor_l k oa s (eq ▸ acc)
  rcases KP.ordinal_trichotomy_l k od co.1.1 with eq | dy | yd
  · subst δ
    rcases u with top | recd
    · have cf := (h.tops.2.2.2.2 y top.1).1
      obtain ⟨b,by',cover⟩ := capture params fn cf co.2.1
      exact bad ((early b by').transfer fun x xu _ => cover x xu)
    · exact bad ((records y inside U recd).transfer fun x xu xy c xc =>
        ⟨x,xu,sub x xy,xc⟩)
  · obtain ⟨V,row,cut⟩ := h.limit_test zf u dy acc
    exact bad ((records δ inside V row).transfer fun x xu xd c xc =>
      ⟨x,(cut x).mpr ⟨xu,xd⟩,sub x xd,xc⟩)
  · obtain ⟨v,_,yv,vu⟩ := acc.2 y yd
    exact KP.mem_irrefl_d k y (co.1.1.transitive v (co.2.1 v vu) y yv)

/-- Lemma 3(iii), including any new tests introduced by end extension. -/
theorem lemmaThree_iii (h : p.Valid (pairs Z) ω θ L) (h' : q.Valid (pairs Z) ω θ L)
    (le : q.Extends (pairs Z) p) (oa : M.IsOrdinal α) (s : M.SuccessorOf α β)
    (sub : M.MemberSubset α p.length) (fn : M.IsSetFunctionFromTo (pairs Z) f α ω) :
    OmitsTests (pairs Z) ω E f α q.graph q.records ↔
      OmitsTests (pairs Z) ω E f α p.graph p.records := by
  rw [h'.omits_iff params oa s fn, h.omits_iff params oa s fn]
  have rows {η V} (ea : M.mem η α) : Row (pairs Z) q.records η V ↔ Row (pairs Z) p.records η V :=
    let read := (le.2 η (sub η ea)).2.2
    and_congr (exists_congr read) (forall_congr' fun x => iff_congr Iff.rfl (read x))
  exact ⟨fun good η ea V row => good η ea V ((rows ea).mpr row),
    fun good η ea V row => good η ea V ((rows ea).mp row)⟩

end Erdos739.Q
