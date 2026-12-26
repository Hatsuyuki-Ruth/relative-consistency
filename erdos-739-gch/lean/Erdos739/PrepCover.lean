module

public import Erdos739.PrepPatternBound

@[expose] public section

/-!
# Bounded representatives for every pattern

For fixed β choose the least bound containing a representative of each
pattern, including its entire support. There are at most θ choices, so
regularity of λ gives a common strict bound.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

variable {ω θ L E : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (ch : ∀ P, M.IsPowerSetOf P ω → M.CardinalLessOrEqual (pairs Z) P θ)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Appears / appears_m[𝒞] (ω θ L E S β key h) in M using I :=
  ⟪∃ i ∈ h, ∃ v x k t d A F l D, entry_sat_l(i,v,S) ∧ Triple(v,x,k,t) ∧ Pack(x,d,A,F,l,D) ∧
    Legal(ω,θ,L,E,d,A,F,l,D) ∧ i ∈ A ∧ A ⊆ h ∧ k ∈ θ ∧ functionFromTo(t,d,θ) ∧
    Pattern(β,E,i,d,A,F,l,D,k,t,key)⟫

set_predicate Covers / covers_m[𝒞] (ω θ L E S β h) in M using I :=
  ⟪∀ key, Appears(ω,θ,L,E,S,β,key,L) → Appears(ω,θ,L,E,S,β,key,h)⟫

end

variable {S β key h : M.Domain}

theorem appears_iff :
    Appears (pairs Z) ω θ L E S β key h ↔
      ∃ i, M.mem i h ∧ ∃ s k t, Tagged (pairs Z) ω θ L E S i s k t ∧
        M.MemberSubset s.support h ∧ HasPattern (pairs Z) β E i s k t key := by
  constructor
  · rintro ⟨i,hi,v,x,k,t,d,A,F,l,D,iv,vt,code,hs,ia,sub,hk,fn,pat⟩
    exact ⟨i,hi,⟨d,A,F,l,D⟩,k,t,⟨hs,ia,hk,fn,x,v,code,vt,iv⟩,sub,pat⟩
  · rintro ⟨i,hi,s,k,t,⟨hs,ia,hk,fn,x,v,code,vt,iv⟩,sub,pat⟩
    exact ⟨i,hi,v,x,k,t,_,_,_,_,_,iv,vt,code,hs,ia,sub,hk,fn,pat⟩

theorem Appears.mono {h'} (app : Appears (pairs Z) ω θ L E S β key h)
    (sub : M.MemberSubset h h') : Appears (pairs Z) ω θ L E S β key h' := by
  obtain ⟨i,hi,s,k,t,tag,sh,pat⟩ := appears_iff.mp app
  exact appears_iff.mpr ⟨i,sub i hi,s,k,t,tag,fun x hx => sub x (sh x hx),pat⟩

include params in
theorem appears_early (app : Appears (pairs Z) ω θ L E S β key L) :
    ∃ h, M.mem h L ∧ Appears (pairs Z) ω θ L E S β key h := by
  obtain ⟨i,_,s,k,t,tag,sub,pat⟩ := appears_iff.mp app
  have zf := ZFC.models_zf_l Z
  have wt := params.omega_lt zf
  have tl := mem_hartogs zf params.theta.1 params.lambda
  have wl := params.lambda.1.transitive θ tl ω wt
  obtain ⟨h,hl,sh⟩ := strict_bound params.regular.2 sub wl tag.1.2.2.1
  exact ⟨h,hl,appears_iff.mpr ⟨i,sh i tag.2.1,s,k,t,tag,sh,pat⟩⟩

include params ch

theorem cover_exists (S : M.Domain) (bl : M.mem β L) :
    ∃ h, M.mem h L ∧ Covers (pairs Z) ω θ L E S β h := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨K,ks,contains⟩ := pattern_bound params ch bl
  obtainₛ X, spec := ⟪y ∈ K | Appears(ω,θ,L,E,S,β,y,L)⟫ using I
  have small := restrict_bound zf (X := X) (fun y hy => ((spec y).mp hy).1) ks
  obtainₛ Y, im, f, fn, gr := ⟪y ∈ X ↦ h | h ∈ L ∧ Appears(ω,θ,L,E,S,β,y,h) ∧
    ∀ a ∈ h, ¬ Appears(ω,θ,L,E,S,β,y,a)⟫ using I
  case total =>
    intro y hy
    obtain ⟨h,hl,app⟩ := appears_early params ((spec y).mp hy).2
    obtainₛ A, read := ⟪a ∈ L | Appears(ω,θ,L,E,S,β,y,a)⟫ using I
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ a, M.mem a A from ⟨h,(read h).mpr ⟨hl,app⟩⟩)
    obtain ⟨vl,ok⟩ := (read v).mp hv
    exact ⟨v,vl,ok,fun a av good => least a
      ((read a).mpr ⟨params.lambda.1.transitive _ vl a av,good⟩) av⟩
  case unique =>
    rintro y _ a v ⟨al,ha,ma⟩ ⟨vl,hv,mv⟩
    rcases params.lambda.1.compare_eq_l Z.1 al vl with eq | av | va
    · exact eq
    · exact (mv a av ha).elim
    · exact (ma v va hv).elim
  have yx := ZFC.surjection_bound_l I Z fn (by
    intro a ha
    obtain ⟨y,hy,g⟩ := (im a).mp ha
    exact ⟨y,hy,(gr y a).mpr ⟨hy,g⟩⟩)
  have yl : M.MemberSubset Y L := by
    intro a ha
    obtain ⟨_,_,al,_⟩ := (im a).mp ha
    exact al
  obtain ⟨h,hl,sub⟩ := strict_bound params.regular.2 yl
    (mem_hartogs zf params.theta.1 params.lambda) (compose_bound zf yx small)
  refine ⟨h,hl,fun y app => ?_⟩
  obtain ⟨i,_,s,k,t,tag,_,pat⟩ := appears_iff.mp app
  have hy := (spec y).mpr ⟨contains S i s k t y tag pat,app⟩
  obtain ⟨a,ha,ya⟩ := fn.2.2 y hy
  have good := ((gr y a).mp ya).2.2.1
  exact good.mono ((params.lambda.1.mem hl).transitive _ (sub a ha))

end Erdos739.Prep
