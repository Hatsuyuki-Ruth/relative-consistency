module

public import Erdos739.DirectSize

@[expose] public section

/-!
# Distinct bookkeeping slots at or after each stage

Fix an internal injection J from Λ × Λ into Λ. Give each pair (α,j)
a disjoint set of Λ candidates by applying J a second time, then use
the first candidate outside α. This chooses all the slots in the model.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ P i j : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Candidate / candidate_m[𝒞] (Λ J p y) in M using I :=
  ⟪∃ c, pairIn(p,c,J) ∧ ∃ k ∈ Λ, Packed(J,c,k,y)⟫

set_predicate Available / available_m[𝒞] (Λ J p y) in M using I :=
  ⟪y ∈ Λ ∧ Candidate(Λ,J,p,y) ∧ ∃ α j, kpair0_sat_l(p,α,j) ∧ ¬ y ∈ α⟫

end

/-- A row of J cannot lie entirely in a smaller ordinal. -/
theorem available_slot (inf : M.IsInfiniteCardinal (pairs Z) x Λ)
    (prod : M.IsCartesianProduct (pairs Z) P Λ Λ)
    (inj : M.IsSetInjectionFromTo (pairs Z) J P Λ) (hp : M.mem a P) :
    ∃ y, Available (pairs Z) Λ J a y := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have pair : Pairing I Λ J := ⟨P,prod,inj⟩
  obtain ⟨α,al,j,_,aj⟩ := (prod a).mp hp
  obtain ⟨c,cl,ac⟩ := inj.1.2.2 a hp
  apply Classical.byContradiction; intro none
  obtainₛ f, fn, read := ⟪k ∈ Λ ↦ y ∈ α | Packed(J,c,k,y)⟫ using I
  case total =>
    intro k kl
    obtain ⟨y,_,h⟩ := pair.pack cl kl
    exact ⟨y,h⟩
  case unique => exact fun _ _ _ _ => pair.unique
  case bound =>
    intro k y kl h
    obtain ⟨v,vc,vy⟩ := h
    apply Classical.byContradiction; intro ya
    exact none ⟨y,inj.1.output_mem_of_pairMember vy,⟨c,ac,k,kl,v,vc,vy⟩,α,j,aj,ya⟩
  apply ZF.cardinal_not_le_member_l I zf inf.1 al
  refine ⟨f,fn,fun k l y ky ly => ?_⟩
  exact (pair.decode ((read k y).mp ky).2 ((read l y).mp ly).2).2

/-- A single internal injection schedules every pair (α,j) at a
different slot ξ with α ≤ ξ < Λ. -/
theorem bookkeeping_slots {ω} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (pairs Z) ω Λ) :
    ∃ P F, M.IsCartesianProduct (pairs Z) P Λ Λ ∧ M.IsSetInjectionFromTo (pairs Z) F P Λ ∧
      ∀ α j ξ, Packed (pairs Z) F α j ξ → M.MemberSubset α ξ := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨J,P,prod,inj⟩ := pairing_exists (I := I) zf hw inf
  obtainₛ F, fn, read := ⟪p ∈ P ↦ y ∈ Λ | Available(Λ,J,p,y) ∧
    ∀ v ∈ y, ¬ Available(Λ,J,p,v)⟫ using I
  case total =>
    intro p hp
    obtain ⟨y,h⟩ := available_slot inf prod inj hp
    obtainₛ A, spec := ⟪v ∈ Λ | Available(Λ,J,p,v)⟫ using I
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ u, M.mem u A from ⟨y,(spec y).mpr ⟨h.1,h⟩⟩)
    exact ⟨v,((spec v).mp hv).2,fun a av ha => least a ((spec a).mpr ⟨ha.1,ha⟩) av⟩
  case unique =>
    rintro _ _ a v ⟨ha,ma⟩ ⟨hv,mv⟩
    rcases inf.1.1.compare_eq_l Z.1 ha.1 hv.1 with eq | av | va
    · exact eq
    · exact (mv a av ha).elim
    · exact (ma v va hv).elim
  case bound => exact fun _ _ _ h => h.1.1
  refine ⟨P,F,prod,⟨fn,?_⟩,?_⟩
  · intro p q y py qy
    obtain ⟨c,pc,k,_,ck⟩ := ((read p y).mp py).2.1.2.1
    obtain ⟨e,qe,l,_,el⟩ := ((read q y).mp qy).2.1.2.1
    have pair : Pairing I Λ J := ⟨P,prod,inj⟩
    exact inj.2 p q c pc ((pair.decode el ck).1 ▸ qe)
  · rintro α j ξ ⟨p,code,pi⟩
    obtain ⟨hp,⟨il,_,a,b,ab,na⟩,_⟩ := (read p ξ).mp pi
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code ab
    obtain ⟨s,sl,t,_,st⟩ := (prod p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code st
    rcases inf.1.1.compare_eq_l Z.1 sl il with eq | lt | gt
    · exact fun _ h => eq ▸ h
    · exact (inf.1.1.mem il).transitive _ lt
    · exact (na gt).elim

end Erdos739.Direct
