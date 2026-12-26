module

public import Erdos739.QExceptional

@[expose] public section

/-! # Relabelling the ordinary vertices and combining the three maps -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}

structure Relabel (I : 𝒞.Interpretation M) (ω E e j : M.Domain) : Prop where
  inj : M.IsSetInjectionFromTo I j ω ω
  colours : ∀ i c, M.PairMember I i c j → M.mem c E ∧ M.mem e c
  increasing : ∀ i k c b, M.mem i k → M.PairMember I i c j → M.PairMember I k b j → M.mem c b

/-- Enumerate all even numbers strictly above the reserved colour in
increasing order. This gives an explicit bound on each finite image. -/
theorem relabel_exists (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
    (ew : M.mem e ω) : ∃ j, Relabel I ω E e j := by
  have kp := ZF.modelsKP Z
  have lim := params.omega.isLimitOrdinal kp
  obtainₛ Y, spec := ⟪c ∈ E | e ∈ c⟫
  have sub : M.MemberSubset Y ω := fun c cy => ((params.even c).mp ((spec c).mp cy).1).1
  have inf : ¬ Finite_d I ω Y := by
    intro fin
    obtain ⟨n,nw,bd⟩ := (Combinatorics.fe_fin_iff_bound_l I Z params.omega sub).mp fin
    obtain ⟨m,mw,nm,em⟩ := larger Z lim nw ew
    obtain ⟨a,aw,ma,odd⟩ := odd_above Z params mw
    obtain ⟨c,sc,cw⟩ := params.omega.1.2 a aw
    have even := (Descriptive.gm_even_successor_l I Z params.omega aw sc).mpr
      (fun ev => odd ((params.even a).mpr ⟨aw,ev⟩))
    have oc := lim.1.mem cw
    have mc := (sc m).mpr (.inl ma)
    have cy := (spec c).mpr ⟨(params.even c).mpr ⟨cw,even⟩,oc.transitive m mc e em⟩
    exact KP.mem_irrefl_d kp c (oc.transitive n (oc.transitive m mc n nm) c (bd c cy))
  obtain ⟨j,jf,inc⟩ := Combinatorics.sp_increasing_enum_l I Z params.omega sub inf
  have hit i c (ic : M.PairMember I i c j) := jf.1.1.output_mem_of_pairMember ic
  refine ⟨j, ⟨⟨jf.1.1.1, jf.1.1.2.1, ?_⟩, jf.1.2⟩, fun i c ic => (spec c).mp (hit i c ic), inc⟩
  intro i iw
  obtain ⟨c,cy,ic⟩ := jf.1.1.2.2 i iw
  exact ⟨c,sub c cy,ic⟩

section
variable (J : 𝒞.Interpretation M)

/-- Use old values first, then exceptional values, the prescribed value and
finally ordinary even values. -/
set_predicate Pick / pick_m[𝒞] (A α f g c j d e x k) in M using J :=
  ⟪(x ∈ α → pairIn(x,k,f)) ∧
    (Exceptional(A,α,x) → pairIn(x,k,g)) ∧
    (¬ x ∈ α → ¬ Exceptional(A,α,x) →
      (Formula.satisfies_extensionalEq_iff_eq(x,d) → Formula.satisfies_extensionalEq_iff_eq(k,e)) ∧
      (¬ Formula.satisfies_extensionalEq_iff_eq(x,d) → ∃ i, pairIn(x,i,c) ∧ pairIn(i,k,j)))⟫

end

/-- The colouring data on a given interval. The auxiliary colouring c
need only separate edges with both endpoints new. -/
structure Inputs (I : 𝒞.Interpretation M) (ω E A α β f g c j e : M.Domain) : Prop where
  old : M.IsSetFunctionFromTo I f α ω
  odd : M.IsSetFunctionFromTo I g β ω
  safe : ∀ y k, M.PairMember I y k g → SafeOdd I E A α f e g y k
  base : M.IsSetFunctionFromTo I c β ω
  proper : ∀ x y, ¬ M.mem x α → M.PairMember I x y A → ¬ SameValue I c x y
  code : Relabel I ω E e j
  reserved : M.mem e ω

variable {F : M.Domain}

def Combined (I : 𝒞.Interpretation M) (ω A α β f g c j d e F : M.Domain) : Prop :=
  M.IsSetFunctionFromTo I F β ω ∧
    ∀ x k, M.PairMember I x k F → Pick I A α f g c j d e x k

theorem Inputs.combine (Z : M.Models ZF) (h : Inputs I ω E A α β f g c j e) (d : M.Domain) :
    ∃ F, Combined I ω A α β f g c j d e F := by
  obtainₛ F, fn, read := ⟪x ∈ β ↦ k ∈ ω | Pick(A,α,f,g,c,j,d,e,x,k)⟫ using I
  case total =>
    intro x xb
    by_cases xa : M.mem x α
    · obtain ⟨v,_,xv⟩ := h.old.2.2 x xa
      exact ⟨v,fun _ => xv, fun ex => (ex.1 xa).elim,fun nx => (nx xa).elim⟩
    by_cases ex : Exceptional I A α x
    · obtain ⟨v,_,xv⟩ := h.odd.2.2 x xb
      exact ⟨v,fun a => (xa a).elim,fun _ => xv,fun _ no => (no ex).elim⟩
    by_cases eq : x = d
    · exact ⟨e,fun a => (xa a).elim,fun a => (ex a).elim,fun _ _ =>
        ⟨fun _ => rfl,fun ne => (ne eq).elim⟩⟩
    obtain ⟨i,iw,xi⟩ := h.base.2.2 x xb
    obtain ⟨v,_,iv⟩ := h.code.inj.1.2.2 i iw
    exact ⟨v,fun a => (xa a).elim,fun a => (ex a).elim,fun _ _ =>
      ⟨fun a => (eq a).elim,fun _ => ⟨i,xi,iv⟩⟩⟩
  case unique =>
    intro x _ a b ha hb
    by_cases xa : M.mem x α
    · exact h.old.1.2 x a b (ha.1 xa) (hb.1 xa)
    by_cases ex : Exceptional I A α x
    · exact h.odd.1.2 x a b (ha.2.1 ex) (hb.2.1 ex)
    obtain ⟨a₁,a₂⟩ := ha.2.2 xa ex
    obtain ⟨b₁,b₂⟩ := hb.2.2 xa ex
    by_cases eq : x = d
    · exact (a₁ eq).trans (b₁ eq).symm
    obtain ⟨i,xi,ia⟩ := a₂ eq
    obtain ⟨l,xl,lb⟩ := b₂ eq
    have same := h.base.1.2 x i l xi xl
    subst l
    exact h.code.inj.1.1.2 i a b ia lb
  case bound =>
    intro x v _ hv
    by_cases xa : M.mem x α
    · exact h.old.output_mem_of_pairMember (hv.1 xa)
    by_cases ex : Exceptional I A α x
    · exact h.odd.output_mem_of_pairMember (hv.2.1 ex)
    obtain ⟨one,other⟩ := hv.2.2 xa ex
    by_cases eq : x = d
    · exact (one eq).symm ▸ h.reserved
    obtain ⟨_,_,iv⟩ := other eq
    exact h.code.inj.1.output_mem_of_pairMember iv
  exact ⟨F,fn,fun x v h => ((read x v).mp h).2⟩

end Erdos739.Q
