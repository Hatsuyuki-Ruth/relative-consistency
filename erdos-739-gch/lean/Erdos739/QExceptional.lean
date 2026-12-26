module

public import Erdos739.QOmission

@[expose] public section

/-!
# Lemma 3. Choosing the exceptional colours

A new vertex is exceptional when it has an old neighbour. Recursively
choose an odd colour for each exceptional vertex, avoiding the prescribed
colour and the colours of its old neighbours and of its one possible earlier exceptional
neighbour. The recursion uses dummy values at the other indices.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Exceptional / exceptional_m[𝒞] (A α t) in M using I :=
  ⟪¬ t ∈ α ∧ ∃ x ∈ α, pairIn(x,t,A)⟫

set_predicate SafeOdd / safeOdd_m[𝒞] (E A α f e g y c) in M using I :=
  ⟪Exceptional(A,α,y) → ¬ c ∈ E ∧ e ∈ c ∧
    (∀ x ∈ α, pairIn(x,y,A) → ¬ pairIn(x,c,f)) ∧
    ∀ x ∈ y, Exceptional(A,α,x) → pairIn(x,y,A) → ¬ pairIn(x,c,g)⟫

set_predicate OddStep / oddStep_m[𝒞] (ω E A α f e g c) in M using I :=
  ⟪c ∈ ω ∧ ∃ y, Formula.satisfies_isDomain_iff(y,g) ∧ SafeOdd(E,A,α,f,e,g,y,c) ∧
    ∀ a ∈ c, ¬ SafeOdd(E,A,α,f,e,g,y,a)⟫

end

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}

theorem State.Valid.unique_exceptional (Z : M.Models ZF) (o : M.IsOrdinal L)
    (h : Valid I ω θ L p) (oa : M.IsOrdinal α) (u : Test I p.graph p.records t U)
    (xu : M.mem x U) (yu : M.mem y U)
    (ex : Exceptional I p.graph α x) (ey : Exceptional I p.graph α y) : x = y :=
  (h.test Z u).2.2.1.unique_exceptional Z (o.mem h.1) h.ladders.1 oa xu yu ex.1 ey.1 ex.2 ey.2

theorem State.Valid.safe_odd (Z : M.Models ZF) (o : M.IsOrdinal L) (hw : M.IsOmega ω)
    (h : Valid I ω θ L p) (oa : M.IsOrdinal α) (ew : M.mem e ω)
    (om : OmitsTests I ω E f α p.graph p.records) (history : M.IsSetFunctionFromTo I g y ω) :
    ∃ c, M.mem c ω ∧ SafeOdd I E p.graph α f e g y c := by
  by_cases hy : Exceptional I p.graph α y
  case neg => exact ⟨e, ew, fun ex => (hy ex).elim⟩
  obtain ⟨x,_,xy⟩ := hy.2
  obtain ⟨U,_,row,_⟩ := h.ladders.2 y (h.ladders.1 x y xy).1 ⟨x,xy⟩
  have u : Test I p.graph p.records y U := .inl ⟨⟨x,xy⟩,row⟩
  have k := ZF.modelsKP Z
  have lim := hw.isLimitOrdinal k
  have bound : ∃ n, M.mem n ω ∧ M.mem e n ∧ ∀ a, M.mem a y → Exceptional I p.graph α a →
      M.PairMember I a y p.graph → ∀ c, M.PairMember I a c g → M.mem c n := by
    by_cases hprev : ∃ v, M.mem v y ∧ Exceptional I p.graph α v ∧ M.PairMember I v y p.graph
    · obtain ⟨v,vy,ev,edge⟩ := hprev
      obtain ⟨w,ww,vw⟩ := history.2.2 v vy
      obtain ⟨n,nw,en,wn⟩ := larger Z lim ew ww
      refine ⟨n,nw,en,fun a _ ea ay c ac => ?_⟩
      have av := h.unique_exceptional Z o oa u ((row a).mpr ay) ((row v).mpr edge) ea ev
      subst a
      exact history.1.2 v w c vw ac ▸ wn
    · obtain ⟨n,nw,en⟩ := lim.2.2 e ew
      exact ⟨n,nw,en,fun a ay ea edge => (hprev ⟨a,ay,ea,edge⟩).elim⟩
  obtain ⟨n,nw,en,bd⟩ := bound
  obtain ⟨c,cw,nc,odd,miss⟩ := om y U u n nw
  have oc := lim.1.mem cw
  exact ⟨c,cw,fun _ => ⟨odd,oc.transitive n nc e en,
    fun a aa ay => miss a ((row a).mpr ay) aa, fun a ay ea edge ac =>
      KP.mem_irrefl_d k c (oc.transitive n nc c (bd a ay ea edge c ac))⟩⟩

/-- Internal transfinite recursion on β. The choice operation is total
even on histories that do not themselves satisfy the colouring rules. -/
theorem State.Valid.odd_map (Z : M.Models ZF) (o : M.IsOrdinal L) (hw : M.IsOmega ω)
    (h : Valid I ω θ L p) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (ew : M.mem e ω)
    (om : OmitsTests I ω E f α p.graph p.records) :
    ∃ g, M.IsSetFunctionFromTo I g β ω ∧ ∀ y c, M.PairMember I y c g →
      SafeOdd I E p.graph α f e g y c := by
  let A := p.graph
  let ρ := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push E).push A).push α).push f).push e
  let op : BinarySchema 6 :=
    {code := closedₛ (oddStep_m 𝒞 (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read g c : op.denote ρ g c ↔ OddStep I ω E A α f e g c := readₛ oddStep_sat_l I ..
  have k := ZF.modelsKP Z
  have ow := hw.isOrdinal k
  have total : M.IsClassFunctionOnSequencesInBelow I (op.denote ρ) β ω := by
    rintro r ⟨_,v,_,_,fn⟩
    obtain ⟨c,cw,ok⟩ := h.safe_odd Z o hw oa ew om fn
    obtainₛ X, spec := ⟪a ∈ ω | SafeOdd(E,A,α,f,e,r,v,a)⟫ using I
    obtain ⟨m,mx,least⟩ := KP.mem_minimal_exists_d k
      (show ∃ a, M.mem a X from ⟨c,(spec c).mpr ⟨cw,ok⟩⟩)
    obtain ⟨mw,safe⟩ := (spec m).mp mx
    have min a (am : M.mem a m) (good : SafeOdd I E A α f e r v a) :=
      least a ((spec a).mpr ⟨ow.transitive m mw a am,good⟩) am
    refine ⟨m,(read r m).mpr ⟨mw,v,fn.2.1,safe,min⟩,fun a ha => ?_⟩
    obtain ⟨aw,t,dom,other,low⟩ := (read r a).mp ha
    have eq := dom.eq Z.1 fn.2.1
    subst t
    rcases ow.compare_eq_l Z.1 aw mw with eq | am | ma
    · exact eq
    · exact (min a am other).elim
    · exact (low m ma safe).elim
  obtain ⟨g,gf,step⟩ := ZF.recursiveSequenceIn_exists Z I ρ op ob ob (.inl rfl)
    total (fun r c _ hc => ((read r c).mp hc).1)
  refine ⟨g,gf.2,fun y c yc ey => ?_⟩
  have yb := gf.2.input_mem_of_pairMember yc
  obtain ⟨r,rest,chosen⟩ := step y yb c yc
  obtain ⟨_,t,dom,safe,_⟩ := (read r c).mp chosen
  have eq := dom.eq Z.1 (rest.isDomainOf gf.2.2.1 (ob.transitive y yb))
  subst t
  obtain ⟨odd,ec,old,prev⟩ := safe ey
  exact ⟨odd,ec,old,fun x xy ex edge xc => prev x xy ex edge ((rest.2 x c).mpr ⟨xy,xc⟩)⟩

end Erdos739.Q
