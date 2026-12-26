module

public import Erdos739.QPartial

@[expose] public section

/-! # Lemma 3(i). Reaching a limit by a maximal partial colouring -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}
variable {R S X F : M.Domain}

/-- The next interval ends just after the least point of R outside
the current domain. Its only possible new prescription is at t. -/
theorem Guide.next (Z : M.Models ZF) (guide : Guide I A D β R S)
    (oa : M.IsOrdinal α) (ab : M.mem α β) :
    ∃ t σ, M.mem t R ∧ ¬ M.mem t α ∧ M.SuccessorOf σ t ∧ M.mem σ β ∧
      M.MemberSubset α σ ∧ Cut R σ ∧
      ∀ x, M.mem x R → M.mem x σ → ¬ M.mem x α → x = t := by
  have k := ZF.modelsKP Z
  have lim := guide.cofinal.1
  obtain ⟨a,ar,aa⟩ := (guide.cofinal.2.2 α).mp ab
  have na : ¬ M.mem a α := fun ha => KP.mem_irrefl_d k α (oa.transitive a ha α aa)
  obtainₛ W, read := ⟪v ∈ R | ¬ v ∈ α⟫
  obtain ⟨t,tw,least⟩ := KP.mem_minimal_exists_d k
    (show ∃ v, M.mem v W from ⟨a,(read a).mpr ⟨ar,na⟩⟩)
  obtain ⟨tr,nt⟩ := (read t).mp tw
  have tb := guide.cofinal.2.1 t tr
  obtain ⟨σ,s⟩ := KP.exists_successor k t
  have ts := s.predecessor_mem
  refine ⟨t,σ,tr,nt,s,succ_lt Z lim tb s,?_,?_,?_⟩
  · intro x xa
    apply (s x).mpr
    left
    rcases lim.1.compare_eq_l Z.1 ab tb with eq | at' | ta
    · exact eq ▸ xa
    · exact (lim.1.mem tb).transitive α at' x xa
    · exact (nt ta).elim
  · intro x xs
    exact ⟨t,ts,tr,((s x).mp xs).elim Or.inr (fun h => .inl (Z.1.eq_of_same_members x t h))⟩
  · intro x xr xs nx
    exact Z.1.eq_of_same_members x t (((s x).mp xs).resolve_left
      (least x ((read x).mpr ⟨xr,nx⟩)))

/-- When t is prescribed, each old vertex x lies at or below an earlier
point of R. The guide ensures that every earlier neighbour of t lies above x. -/
theorem Guide.free (Z : M.Models ZF) (guide : Guide I A D β R S) (oa : M.IsOrdinal α)
    (ab : M.mem α β) (cut : Cut R α) (ts : M.mem t S) (nt : ¬ M.mem t α) :
    ¬ Exceptional I A α t := by
  rintro ⟨_,x,xa,xt⟩
  obtain ⟨v,va,vr,le⟩ := cut x xa
  have ob := guide.cofinal.1.1
  have tb := guide.cofinal.2.1 t (guide.sub t ts)
  have vt : M.mem v t := by
    rcases ob.compare_eq_l Z.1 ab tb with eq | at' | ta
    · exact eq ▸ va
    · exact (ob.mem tb).transitive α at' v va
    · exact (nt ta).elim
  have vx := guide.clear t ts v vr vt x xt
  exact KP.mem_irrefl_d (ZF.modelsKP Z) x
    (le.elim (fun eq => eq.symm ▸ vx) (fun xv => (oa.mem xa).transitive v vx x xv))

variable (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
  (h : p.Valid I ω θ L)
include Z params h

theorem Partial.step (guide : Guide I p.graph p.records β R S) (ew : M.mem e ω)
    (ih : ∀ a, M.mem a β → Solution I ω p.graph p.records a)
    (part : Partial I ω p.graph p.records β R S e α f) (ab : M.mem α β) :
    ∃ F σ, Partial I ω p.graph p.records β R S e σ F ∧ M.MemberSubset f F ∧
      ¬ M.MemberSubset F f := by
  have ob := guide.cofinal.1.1
  obtain ⟨t,σ,_,nt,s,sb,sub,cut,only⟩ := guide.next Z part.1 ab
  have os := ob.mem sb
  have reserve : ∃ d, (M.mem d σ → ¬ Exceptional I p.graph α d) ∧ (M.mem t S → t = d) := by
    by_cases ts : M.mem t S
    · exact ⟨t,fun _ => guide.free Z part.1 ab part.2.2.1 ts nt,fun _ => rfl⟩
    · exact ⟨σ,fun ss => (KP.mem_irrefl_d (ZF.modelsKP Z) σ ss).elim,fun ht => (ts ht).elim⟩
  obtain ⟨d,free,chosen⟩ := reserve
  obtain ⟨F,good,rest,put⟩ := extend_good Z params h part.1 os sub part.2.2.2.1
    ((ih σ sb).supply α) ew free
  refine ⟨F,σ,⟨os,ob.transitive σ sb,cut,good,?_⟩,restriction_sub rest,?_⟩
  · intro x xs xσ
    by_cases xa : M.mem x α
    · exact ((rest.2 x e).mp (part.2.2.2.2 x xs xa)).2
    have eq := only x (guide.sub x xs) xσ xa
    subst x
    have td := chosen xs
    subst d
    exact put s.predecessor_mem nt
  · intro back
    obtain ⟨k,_,tk⟩ := good.1.2.2 t s.predecessor_mem
    exact nt (part.2.2.2.1.1.input_mem_of_pairMember (up_pair back tk))

omit Z in
/-- The union of a maximal internal chain reaches β. Otherwise the
extension across the next interval would contradict maximality. -/
theorem solution_of_guide (zc : M.Models ZFC) (guide : Guide I p.graph p.records β R S)
    (ih : ∀ a, M.mem a β → Solution I ω p.graph p.records a) :
    Solution I ω p.graph p.records β := by
  have zf := ZFC.models_zf_l zc
  have k := ZF.modelsKP zf
  obtain ⟨e,_,ew⟩ := params.omega.1.1
  obtain ⟨X,pool⟩ := pool_exists zf I ω p.graph p.records β R S e
  obtain ⟨f,fx,max⟩ := maximal_union zc (X := X)
    (fun _ _ chain un => pool.closed chain un zf params.omega ew guide)
  obtain ⟨α,part⟩ := (pool f).mp fx
  rcases KP.ordinal_trichotomy_l k part.1 guide.cofinal.1.1 with eq | ab | ba
  · subst α
    exact ⟨f,part.2.2.2.1⟩
  · obtain ⟨F,σ,next,sub,strict⟩ := part.step zf params h guide ew ih ab
    exact (strict (max F ((pool F).mpr ⟨σ,next⟩) sub)).elim
  · exact (KP.mem_irrefl_d k β (part.2.1 β ba)).elim

end Erdos739.Q
