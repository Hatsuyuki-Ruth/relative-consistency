module

public import Erdos739.RealizationData

@[expose] public section

/-! # Recovering the partial answer function in the ground model

Use the values forced at processed stages. At labels of unprocessed
stages and outside the range of the labelling, use zero. -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ η ρ j k c u v e σ : M.Domain}

set_predicate Follows / follows_m (B R z b N π δ η e u) in M :=
  ⟪∀ ξ ∈ η, ∀ j σ k, entry_sat_l(ξ,j,π) → entry_sat_l(ξ,σ,N) → entry_sat_l(j,k,u) →
    nentry_sat_l(B,R,z,b,σ,δ,k,e)⟫

set_predicate Assigned / assigned_m (B R z b N π δ η e j k) in M :=
  ⟪∃ ξ ∈ η, ∃ σ, entry_sat_l(ξ,j,π) ∧ entry_sat_l(ξ,σ,N) ∧
    nentry_sat_l(B,R,z,b,σ,δ,k,e)⟫

def Known (setup : Setup M) (B R π δ η e : M.Domain) : Prop :=
  ∀ ξ, M.mem ξ η → ∀ j, Entry_d M ξ j π →
    ∃ k, M.mem k setup.θ ∧ Assigned B R setup.z setup.b setup.N π δ η e j k

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

theorem assigned_unique (eb : M.mem e B) (en : e ≠ setup.z)
    (a₁ : Assigned B R setup.z setup.b setup.N π δ η e j k)
    (a₂ : Assigned B R setup.z setup.b setup.N π δ η e j c) : k = c := by
  obtain ⟨ξ,_,σ,xj,xs,v⟩ := a₁
  obtain ⟨ζ,_,τ',zj,zt,w⟩ := a₂
  have eq := run.label.2.2.1 ξ ζ j xj zj
  subst ζ
  have same := run.names.1.2.1.2 ξ σ τ' xs zt
  subst τ'
  exact run.same_value (run.label.2.1 _ _ xj).1 xs eb en v w

theorem complete_answers (eb : M.mem e B) (en : e ≠ setup.z)
    (known : Known setup B R π δ η e) :
    ∃ u, M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ ∧
      Follows B R setup.z setup.b setup.N π δ η e u := by
  have zf := ZFC.models_zf_l Z
  obtainₛ u,fn,read := ⟪j ∈ setup.θ ↦ k ∈ setup.θ |
    (k ∈ setup.θ ∧ Assigned(B,R,setup.z,setup.b,setup.N,π,δ,η,e,j,k)) ∨
    (k = setup.z ∧ ¬ ∃ ξ ∈ η, entry_sat_l(ξ,j,π))⟫ using (pairs Z)
  case total =>
    intro j _
    by_cases has : ∃ ξ, M.mem ξ η ∧ Entry_d M ξ j π
    · obtain ⟨ξ,xe,xj⟩ := has
      obtain ⟨k,kt,val⟩ := known ξ xe j xj
      exact ⟨k,.inl ⟨kt,val⟩⟩
    exact ⟨setup.z,.inr ⟨rfl,has⟩⟩
  case unique =>
    rintro j _ c k (⟨_,v⟩ | ⟨a₁,h₁⟩) (⟨_,w⟩ | ⟨a₂,h₂⟩)
    · exact run.assigned_unique eb en v w
    · obtain ⟨ξ,xe,_,xj,_⟩ := v
      exact (h₂ ⟨ξ,xe,xj⟩).elim
    · obtain ⟨ξ,xe,_,xj,_⟩ := w
      exact (h₁ ⟨ξ,xe,xj⟩).elim
    exact a₁.trans a₂.symm
  case bound =>
    rintro j _ c (⟨ct,_⟩ | ⟨rfl,_⟩)
    · exact ct
    · exact run.base.toValid.zero_lt_theta
  refine ⟨u,fn,?_⟩
  intro ξ xe j σ k xj xs jk
  obtain ⟨_,ζ,_,τ',zj,zt,val⟩ := ((read j k).mp jk).2.resolve_right
    (fun d => d.2 ⟨ξ,xe,xj⟩)
  have eq := run.label.2.2.1 ξ ζ j xj zj
  subst ζ
  have same := run.names.1.2.1.2 ξ σ τ' xs zt
  subst τ'
  exact val

theorem follows_lower (eb : M.mem e B) (ve : Below_d M B R setup.z v e)
    (h : Follows B R setup.z setup.b setup.N π δ η e u) :
    Follows B R setup.z setup.b setup.N π δ η v u := by
  intro ξ xe j σ k xj xs jk
  exact keep_entry run.stage.order (ZFC.models_zf_l Z) (run.base.top run.stage).1
    (run.name (run.label.2.1 _ _ xj).1 xs) eb ve (h ξ xe j σ k xj xs jk)

theorem same_answers (eb : M.mem e B) (en : e ≠ setup.z)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (hv : M.IsSetFunctionFromTo (pairs Z) v setup.θ setup.θ)
    (a₁ : Follows B R setup.z setup.b setup.N π δ η e u)
    (a₂ : Follows B R setup.z setup.b setup.N π δ ρ e v)
    (sub : M.MemberSubset η ρ) (succ : M.SuccessorOf η ξ) (f : M.Domain) :
    CopyAt (pairs Z) π setup.θ ξ f u f v := by
  refine ⟨fun _ _ _ => Iff.rfl,?_⟩
  intro ζ j le zj jt c
  have ze : M.mem ζ η := by
    rcases le with lt | rfl
    · exact (succ ζ).mpr (.inl lt)
    · exact succ.predecessor_mem
  have za := (run.label.2.1 _ _ zj).1
  obtain ⟨σ,zs⟩ := run.name_at za
  obtain ⟨l,_,jl⟩ := hu.2.2 _ jt
  obtain ⟨k,_,jk⟩ := hv.2.2 _ jt
  have eq := run.same_value za zs eb en (a₁ ζ ze j σ l zj zs jl) (a₂ ζ (sub _ ze) j σ k zj zs jk)
  subst k
  exact ⟨fun jc => hu.1.2 _ _ _ jl jc ▸ jk,fun jc => hv.1.2 _ _ _ jk jc ▸ jl⟩

end Run

end Erdos739.Direct.Ladder
