module

public import Erdos739.QInterval

@[expose] public section

/-! # The extension step in Lemma 3(i) and (ii) -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Good / good_m[𝒞] (ω A D β F) in M using I :=
  ⟪functionFromTo(F,β,ω) ∧ Proper(A,F) ∧ FiniteTests(ω,F,β,A,D)⟫

set_predicate Solution / solution_m[𝒞] (ω A D β) in M using I :=
  ⟪∃ F, Good(ω,A,D,β,F)⟫

/-- Part (i) for a single assignment, with all its tests held fixed. -/
set_predicate BoundedColourings / boundedColourings_m[𝒞] (ω A D ρ) in M using I :=
  ⟪Solution(ω,A,D,ρ) ∧ ∀ β ∈ ρ, Solution(ω,A,D,β)⟫

set_predicate Supply / supply_m[𝒞] (ω A D α β) in M using I :=
  ⟪∃ c, functionFromTo(c,β,ω) ∧
    (∀ x y, ¬ x ∈ α → pairIn(x,y,A) → ¬ SameValue(c,x,y)) ∧ FiniteTests(ω,c,β,A,D)⟫

set_predicate Extended / extended_m[𝒞] (ω A D α β f F) in M using I :=
  ⟪functionFromTo(F,β,ω) ∧ Formula.satisfies_isRestriction_iff(f,F,α) ∧
    ProperNew(A,α,F) ∧ ∀ y U, Test(A,D,y,U) → Gains(ω,α,F,U)⟫

end

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}
variable {F : M.Domain}

namespace Extended
variable (ext : Extended I ω A D α β f F)
include ext

theorem omits (Z : M.Models ZF) (hw : M.IsOmega ω) (old : OmitsTests I ω E f α A D) :
    OmitsTests I ω E F β A D := by
  intro y U u n nw
  obtain ⟨m,mw,bd⟩ := ext.2.2.2 y U u
  have k := ZF.modelsKP Z
  have lim := hw.isLimitOrdinal k
  obtain ⟨v,vw,nv,mv⟩ := larger Z lim nw mw
  obtain ⟨c,cw,vc,odd,miss⟩ := old y U u v vw
  have oc := lim.1.mem cw
  refine ⟨c,cw,oc.transitive v vc n nv,odd,fun x xu _ xc => ?_⟩
  by_cases xa : M.mem x α
  · exact miss x xu xa ((ext.2.1.2 x c).mpr ⟨xa,xc⟩)
  · exact KP.mem_irrefl_d k c (oc.transitive m (oc.transitive v vc m mv) c (bd x xu xa c xc))

theorem good (Z : M.Models ZF) (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (label : Labelled I ρ A P) (old : Good I ω A D α f) : Good I ω A D β F := by
  refine ⟨ext.1, ?_, ?_⟩
  · rintro x y edge ⟨k,xk,yk⟩
    by_cases ya : M.mem y α
    · have xa := oa.transitive y ya x (label x y edge).2.1
      exact old.2.1 x y edge ⟨k,(ext.2.1.2 x k).mpr ⟨xa,xk⟩,(ext.2.1.2 y k).mpr ⟨ya,yk⟩⟩
    · exact ext.2.2.1 x y ya edge ⟨k,xk,yk⟩
  · intro y U u
    obtain ⟨m,mw,early⟩ := old.2.2 y U u
    obtain ⟨n,nw,late⟩ := ext.2.2.2 y U u
    have lim := hw.isLimitOrdinal (ZF.modelsKP Z)
    obtain ⟨b,bw,mb,nb⟩ := larger Z lim mw nw
    have ob := lim.1.mem bw
    refine ⟨b,bw,fun x xu _ k xk => ?_⟩
    by_cases xa : M.mem x α
    · exact ob.transitive m mb k (early x xu xa k ((ext.2.1.2 x k).mpr ⟨xa,xk⟩))
    · exact ob.transitive n nb k (late x xu xa k xk)

end Extended

variable (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
  (h : p.Valid I ω θ L)
include Z params h

/-- We need an auxiliary colouring only on the new interval. In the successor
case a constant map suffices, which avoids circular use of part (i). -/
theorem extend_interval (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (ab : M.MemberSubset α β)
    (fn : M.IsSetFunctionFromTo I f α ω) (om : OmitsTests I ω E f α p.graph p.records)
    (supply : Supply I ω p.graph p.records α β)
    (ew : M.mem e ω) (free : M.mem d β → ¬ Exceptional I p.graph α d) :
    ∃ F, Extended I ω p.graph p.records α β f F ∧
      (M.mem d β → ¬ M.mem d α → M.PairMember I d e F) := by
  obtain ⟨c,base,proper,fin⟩ := supply
  obtain ⟨j,rec⟩ := relabel_exists Z params ew
  obtain ⟨g,odd,safe⟩ := h.odd_map Z params.lambda.1 params.omega oa ob ew om
  have input : Inputs I ω E p.graph α β f g c j e :=
    ⟨fn,odd,safe,base,proper,rec,ew⟩
  obtain ⟨F,mix⟩ := input.combine Z d
  exact ⟨F, ⟨mix.1,mix.agrees input ab,mix.proper input Z h.ladders.1,
    fun y U u => mix.gains input Z params.omega (fin y U u)
      (fun _ _ => h.unique_exceptional Z params.lambda.1 oa u)⟩,
    fun db da => mix.prescribed db da (free db)⟩

theorem extend_good (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (ab : M.MemberSubset α β)
    (old : Good I ω p.graph p.records α f) (supply : Supply I ω p.graph p.records α β)
    (ew : M.mem e ω) (free : M.mem d β → ¬ Exceptional I p.graph α d) :
    ∃ F, Good I ω p.graph p.records β F ∧ M.IsRestrictionOf I f F α ∧
      (M.mem d β → ¬ M.mem d α → M.PairMember I d e F) := by
  obtain ⟨F,ext,put⟩ := extend_interval Z params h oa ob ab old.1 (old.2.2.omits Z params)
    supply ew free
  exact ⟨F,ext.good Z params.omega oa h.ladders.1 old,ext.2.1,put⟩

omit Z params h in
theorem Solution.supply (sol : Solution I ω A D β) (α : M.Domain) : Supply I ω A D α β := by
  obtain ⟨c,fn,proper,fin⟩ := sol
  exact ⟨c,fn,fun x y _ => proper x y,fin⟩

/-- Lemma 3(ii) follows from (i) for the fixed assignment. Taking d = β
disables the prescription. The old map may be improper on old edges. -/
theorem lemmaThree_ii_of_i (all : BoundedColourings I ω p.graph p.records p.length)
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (ab : M.MemberSubset α β)
    (br : M.MemberSubset β p.length) (fn : M.IsSetFunctionFromTo I f α ω)
    (om : OmitsTests I ω E f α p.graph p.records)
    (ew : M.mem e ω) (free : M.mem d β → ¬ Exceptional I p.graph α d) :
    ∃ F, M.IsSetFunctionFromTo I F β ω ∧ M.IsRestrictionOf I f F α ∧
      ProperNew I p.graph α F ∧ OmitsTests I ω E F β p.graph p.records ∧
      (M.mem d β → ¬ M.mem d α → M.PairMember I d e F) := by
  have k := ZF.modelsKP Z
  have sol : Solution I ω p.graph p.records β := by
    rcases KP.ordinal_trichotomy_l k ob (params.lambda.1.mem h.1) with eq | lt | gt
    · exact eq.symm ▸ all.1
    · exact all.2 β lt
    · exact (KP.mem_irrefl_d k p.length (br _ gt)).elim
  obtain ⟨F,ext,put⟩ := extend_interval Z params h oa ob ab fn om (sol.supply α) ew free
  exact ⟨F,ext.1,ext.2.1,ext.2.2.1,ext.omits Z params.omega om,put⟩

end Erdos739.Q
