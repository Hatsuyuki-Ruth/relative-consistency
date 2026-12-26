module

public import Erdos739.QBoundary
public import Erdos739.QChain

@[expose] public section

/-! # Partial colourings at the chosen cuts -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}
variable {R S X C F : M.Domain}

/-- A cut is the supremum of t+1 over the selected endpoints below it.
This includes zero, each individual t+1, and the limiting cuts. -/
set_predicate Cut / cut_m (R α) in M :=
  ⟪∀ x ∈ α, ∃ t ∈ α, t ∈ R ∧ (Formula.satisfies_extensionalEq_iff_eq(x,t) ∨ x ∈ t)⟫

section
variable (J : 𝒞.Interpretation M)

set_predicate Partial / partial_m[𝒞] (ω A D β R S e α f) in M using J :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧ α ⊆ β ∧ Cut(R,α) ∧ Good(ω,A,D,α,f) ∧
    ∀ t ∈ S, t ∈ α → pairIn(t,e,f)⟫

end

def Pool (I : 𝒞.Interpretation M) (ω A D β R S e X : M.Domain) : Prop :=
  ∀ f, M.mem f X ↔ ∃ α, Partial I ω A D β R S e α f

theorem pool_exists (Z : M.Models ZF) (I : 𝒞.Interpretation M) (ω A D β R S e : M.Domain) :
    ∃ X, Pool I ω A D β R S e X := by
  obtain ⟨U,prod⟩ := ZF.exists_cartesianProduct Z I β ω
  obtain ⟨W,pow⟩ := ZF.exists_powerSet Z U
  obtainₛ X, spec := ⟪f ∈ W | ∃ α, Partial(ω,A,D,β,R,S,e,α,f)⟫ using I
  refine ⟨X,fun f => (spec f).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨α,_,ab,_,⟨fn,_⟩,_⟩ := h
  apply (pow f).mpr
  intro v vf
  obtain ⟨x,c,code⟩ := fn.1.1 v vf
  have xc : M.PairMember I x c f := ⟨v,code,vf⟩
  exact (prod v).mpr ⟨x,ab x (fn.input_mem_of_pairMember xc),c,fn.output_mem_of_pairMember xc,code⟩

theorem Cut.acc (cut : Cut R δ) (lim : M.IsLimitOrdinal δ) : Oc_acc_d R δ := by
  have above a (ad : M.mem a δ) : ∃ t, M.mem t δ ∧ M.mem a t ∧ M.mem t R := by
    obtain ⟨v,vd,av⟩ := lim.2.2 a ad
    obtain ⟨t,td,tr,le⟩ := cut v vd
    exact ⟨t,td,le.elim (fun eq => eq ▸ av) (fun vt => (lim.1.mem td).transitive v vt a av),tr⟩
  obtain ⟨a,ad⟩ := lim.2.1
  obtain ⟨t,td,_,tr⟩ := above a ad
  exact ⟨⟨t,td,tr⟩,above⟩

/-- A test is either cofinal at the union cut or bounded there by a
vertex in an earlier domain. In the first case the guide and the common
prescription give a singleton image. -/
theorem Guide.finite_union (Z : M.Models ZF) (hw : M.IsOmega ω) (ew : M.mem e ω)
    (guide : Guide I A D β R S) (od : M.IsOrdinal δ) (sub : M.MemberSubset δ β)
    (cut : Cut R δ) (fn : M.IsSetFunctionFromTo I F δ ω)
    (put : ∀ t, M.mem t S → M.mem t δ → M.PairMember I t e F)
    (early : ∀ v, M.mem v δ → ∃ α f, M.mem v α ∧ M.IsOrdinal α ∧
      FiniteTests I ω f α A D ∧ M.IsRestrictionOf I f F α) : FiniteTests I ω F δ A D := by
  intro y U u
  by_cases bdd : ∃ v, M.mem v δ ∧ ∀ x, M.mem x δ → M.mem x U → ¬ M.mem v x
  · obtain ⟨v,vd,bd⟩ := bdd
    obtain ⟨α,f,va,oa,fin,rest⟩ := early v vd
    obtain ⟨n,nw,bound⟩ := fin y U u
    refine ⟨n,nw,fun x xu xd c xc => ?_⟩
    have xa : M.mem x α := by
      rcases od.compare_eq_l Z.1 xd vd with eq | xv | vx
      · exact eq.symm ▸ va
      · exact oa.transitive v va x xv
      · exact (bd x xd xu vx).elim
    exact bound x xu xa c ((rest.2 x c).mpr ⟨xa,xc⟩)
  obtain ⟨s,se,sw⟩ := hw.1.2 e ew
  refine ⟨s,sw,fun x xu xd c xc => ?_⟩
  have acc : Oc_acc_d U δ := by
    refine ⟨⟨x,xd,xu⟩,fun v vd => ?_⟩
    exact Classical.byContradiction fun no =>
      bdd ⟨v,vd,fun t td tu vt => no ⟨t,td,vt,tu⟩⟩
  have xs := guide.limit δ od sub (cut.acc (acc.limit_l od)) y U u acc x xu xd
  exact fn.1.2 x e c (put x xs xd) xc ▸ se.predecessor_mem

namespace Pool
variable (pool : Pool I ω A D β R S e X) (chain : ZFC.Ch_chain_d X C) (un : M.IsUnionOf F C)
include pool chain un

/-- The union of any internal chain is still an admissible partial
colouring. The empty chain gives the function on the empty domain. -/
theorem closed (Z : M.Models ZF) (hw : M.IsOmega ω) (ew : M.mem e ω)
    (guide : Guide I A D β R S) : M.mem F X := by
  have ob := guide.cofinal.1.1
  have part f (fc : M.mem f C) := (pool f).mp (chain.1 f fc)
  have up f (fc : M.mem f C) : M.MemberSubset f F :=
    fun t tf => (un t).mpr ⟨f,fc,tf⟩
  have func : M.IsSetFunction I F := by
    constructor
    · intro t tf
      obtain ⟨f,fc,h⟩ := (un t).mp tf
      obtain ⟨_,_,_,_,⟨fn,_⟩,_⟩ := part f fc
      exact fn.1.1 t h
    · intro x a b xa xb
      obtain ⟨f,fc,ha,hb⟩ := common_pairs chain un xa xb
      obtain ⟨_,_,_,_,⟨fn,_⟩,_⟩ := part f fc
      exact fn.1.2 x a b ha hb
  obtainₛ δ, read := ⟪x ∈ β | ∃ c, pairIn(x,c,F)⟫ using I
  have from_stage x c (xc : M.PairMember I x c F) : M.mem x β ∧ M.mem c ω := by
    obtain ⟨f,fc,xcf⟩ := (union_pair un).mp xc
    obtain ⟨_,_,ab,_,⟨fn,_⟩,_⟩ := part f fc
    exact ⟨ab x (fn.input_mem_of_pairMember xcf),fn.output_mem_of_pairMember xcf⟩
  have fn : M.IsSetFunctionFromTo I F δ ω := by
    refine ⟨func,fun x => (read x).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,fun x xd => ?_⟩
    · obtain ⟨c,xc⟩ := h
      exact (from_stage x c xc).1
    · obtain ⟨_,c,xc⟩ := (read x).mp xd
      exact ⟨c,(from_stage x c xc).2,xc⟩
  have sub : M.MemberSubset δ β := fun x xd => ((read x).mp xd).1
  have origin v (vd : M.mem v δ) :
      ∃ α f, M.mem v α ∧ Partial I ω A D β R S e α f ∧ M.MemberSubset α δ ∧
        M.IsRestrictionOf I f F α := by
    obtain ⟨c,_,vc⟩ := fn.2.2 v vd
    obtain ⟨f,fc,vf⟩ := (union_pair un).mp vc
    obtain ⟨α,h⟩ := part f fc
    have old := h.2.2.2.1.1
    refine ⟨α,f,old.input_mem_of_pairMember vf,h,?_,old.1.1,fun x k => ?_⟩
    · intro x xa
      obtain ⟨i,_,xi⟩ := old.2.2 x xa
      exact fn.input_mem_of_pairMember (up_pair (up f fc) xi)
    · refine ⟨fun xk => ⟨old.input_mem_of_pairMember xk,up_pair (up f fc) xk⟩,?_⟩
      rintro ⟨xa,xk⟩
      obtain ⟨i,_,xi⟩ := old.2.2 x xa
      exact func.2 x i k (up_pair (up f fc) xi) xk ▸ xi
  have od : M.IsOrdinal δ := by
    apply KP.ordinal_of_transitive_l (ZF.modelsKP Z) _ (fun x xd => ob.mem (sub x xd))
    intro v vd x xv
    obtain ⟨_,_,va,h,ad,_⟩ := origin v vd
    exact ad x (h.1.transitive v va x xv)
  have cut : Cut R δ := by
    intro v vd
    obtain ⟨_,_,va,h,ad,_⟩ := origin v vd
    obtain ⟨t,ta,rest⟩ := h.2.2.1 v va
    exact ⟨t,ad t ta,rest⟩
  have put t (ts : M.mem t S) (td : M.mem t δ) : M.PairMember I t e F := by
    obtain ⟨_,_,ta,h,_,rest⟩ := origin t td
    exact ((rest.2 t e).mp (h.2.2.2.2 t ts ta)).2
  refine (pool F).mpr ⟨δ,od,sub,cut,⟨fn,?_,guide.finite_union Z hw ew od sub cut fn put ?_⟩,put⟩
  · rintro x y edge ⟨c,xc,yc⟩
    obtain ⟨f,fc,xf,yf⟩ := common_pairs chain un xc yc
    obtain ⟨_,h⟩ := part f fc
    exact h.2.2.2.1.2.1 x y edge ⟨c,xf,yf⟩
  · intro v vd
    obtain ⟨α,f,va,h,_,rest⟩ := origin v vd
    exact ⟨α,f,va,h.1,h.2.2.2.1.2.2,rest⟩

end Pool
end Erdos739.Q
