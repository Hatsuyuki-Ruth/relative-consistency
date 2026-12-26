module

public import Erdos739.LadderColumnLimit

@[expose] public section

/-! # The common support and supremum at a limit cut of §6

The bounds use only the number of steps and the size of a single
common support. They do not count the full answer functions. -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
  {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {setup : Setup M} {p q s h₀ : State M} {A A' : Q.State M}
  {α β γ ξ ζ η ρ ω θ L E B R H τ b T S P J D N K G F W X Y U V : M.Domain}
  {i j k a c f g u v l x y t e m n w d z π σ δ one old new : M.Domain}
  {root start tags slots Λ : M.Domain} {r r' : Request M}
variable {C₀ C₁ F₀ V₀ K₀ R₀ B₀ T₀ U₀ f₀ u₀ a₀ b₀ δ₀ flag : M.Domain}

def Support (F I : M.Domain) : Prop :=
  ∀ ξ, M.mem ξ I ↔ ∃ i t A K V, At F i t A K V ∧ M.mem ξ K

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
  (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
  (sub : M.MemberSubset β setup.θ)
include h

theorem at_index (ib : M.mem i β) : ∃ t A K V, At F i t A K V := by
  obtain ⟨_,_,_,_,t,A,K,V,_,_,out,_⟩ := h.read ib
  exact ⟨t,A,K,V,out⟩

include all ok profiles

theorem legal (out : At F i t A K V) :
    A.Valid (pairs Z) setup.ω setup.θ setup.L ∧ M.MemberSubset K α ∧
      M.CardinalLessOrEqual (pairs Z) K setup.θ := by
  obtain ⟨_,_,layer⟩ := h.layer_at out
  obtain ⟨_,_,_,row⟩ := layer.some_row all ok profiles
  have hp := h.valid out row
  exact ⟨hp.graph,hp.sub,hp.small⟩

include sub

theorem support : ∃ I, Support F I ∧ M.MemberSubset I α ∧
    M.CardinalLessOrEqual (pairs Z) I setup.θ := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y,im,g,fn,read := ⟪i ∈ β ↦ K | ∃ t ρ A P D V,
    Prior(F,i,t,ρ,A,P,D,K,V)⟫ using (pairs Z)
  case total =>
    intro i ib
    obtain ⟨t,A,K,V,out⟩ := h.at_index ib
    exact ⟨K,t,_,_,_,_,V,out⟩
  case unique =>
    rintro i _ K K' ⟨t,ρ,G,Y,D₀,V,e⟩ ⟨x,σ,G',Y',D',V',e'⟩
    exact (At.unique h.1.2.1 (A := ⟨ρ,G,Y,D₀⟩) (A' := ⟨σ,G',Y',D'⟩) e e').2.2.1
  have spec K : M.mem K Y ↔ ∃ i t A V, At F i t A K V := by
    refine (im K).trans ⟨?_,?_⟩
    · rintro ⟨i,_,t,ρ,G,Y,D₀,V,e⟩
      exact ⟨i,t,⟨ρ,G,Y,D₀⟩,V,e⟩
    · rintro ⟨i,t,A,V,e⟩
      exact ⟨i,h.index e,t,_,_,_,_,V,e⟩
  have small := ZFC.surjection_bound_l (pairs Z) Z fn (by
    intro K ky
    obtain ⟨i,ib,e⟩ := (im K).mp ky
    exact ⟨i,ib,(read i K).mpr ⟨ib,e⟩⟩)
  obtainₛ I,un := ⟪⋃ Y⟫
  have sup : Support F I := by
    intro ξ
    refine (un ξ).trans ⟨?_,?_⟩
    · rintro ⟨K,ky,xk⟩
      obtain ⟨i,t,A,V,e⟩ := (spec K).mp ky
      exact ⟨i,t,A,K,V,e,xk⟩
    · rintro ⟨i,t,A,K,V,e,xk⟩
      exact ⟨K,(spec K).mpr ⟨i,t,A,V,e⟩,xk⟩
  refine ⟨I,sup,?_,ZFC.infinite_union_l (pairs Z) Z ok.params.omega ok.params.infinite
    (Prep.compose_bound zf small (ZF.exists_inclusionInjection zf (pairs Z) sub)) un ?_⟩
  · intro ξ xi
    obtain ⟨_,_,_,_,_,out,xk⟩ := (sup ξ).mp xi
    exact (h.legal all ok profiles out).2.1 ξ xk
  · intro K ky
    obtain ⟨_,_,_,_,out⟩ := (spec K).mp ky
    exact (h.legal all ok profiles out).2.2

theorem supremum : ∃ δ, M.mem δ setup.L ∧ ∀ x, M.mem x δ ↔ Reached F β x := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y,im,g,fn,read := ⟪i ∈ β ↦ ρ | ∃ t A P D K V,
    Prior(F,i,t,ρ,A,P,D,K,V)⟫ using (pairs Z)
  case total =>
    intro i ib
    obtain ⟨t,A,K,V,out⟩ := h.at_index ib
    exact ⟨_,t,_,_,_,K,V,out⟩
  case unique =>
    rintro i _ ρ σ ⟨t,G,Y,D₀,K,V,e⟩ ⟨x,G',Y',D',K',V',e'⟩
    exact congrArg Q.State.length
      (At.unique h.1.2.1 (A := ⟨ρ,G,Y,D₀⟩) (A' := ⟨σ,G',Y',D'⟩) e e').2.1
  have small := ZFC.surjection_bound_l (pairs Z) Z fn (by
    intro ρ ry
    obtain ⟨i,ib,e⟩ := (im ρ).mp ry
    exact ⟨i,ib,(read i ρ).mpr ⟨ib,e⟩⟩)
  have yl : M.MemberSubset Y setup.L := by
    intro ρ ry
    obtain ⟨i,_,t,G,Y₀,D₀,K,V,e⟩ := (im ρ).mp ry
    exact (h.legal all ok profiles (A := ⟨ρ,G,Y₀,D₀⟩) e).1.1
  have size := Prep.compose_bound zf small (ZF.exists_inclusionInjection zf (pairs Z) sub)
  obtainₛ δ,un := ⟪⋃ Y⟫
  have o := ok.params.lambda.1
  have od : M.IsOrdinal δ := by
    apply KP.ordinal_of_transitive_l (ZF.modelsKP zf)
    · intro a ha b ba
      obtain ⟨ρ,ry,ar⟩ := (un a).mp ha
      exact (un b).mpr ⟨ρ,ry,(o.mem (yl ρ ry)).transitive a ar b ba⟩
    · intro a ha
      obtain ⟨ρ,ry,ar⟩ := (un a).mp ha
      exact (o.mem (yl ρ ry)).mem ar
  refine ⟨δ,(ok.params.lambda.2 δ od).mpr (ZFC.infinite_union_l (pairs Z) Z
    ok.params.omega ok.params.infinite size un fun ρ ry =>
      (ok.params.lambda.2 ρ (o.mem (yl ρ ry))).mp (yl ρ ry)),?_⟩
  intro x
  refine (un x).trans ⟨?_,?_⟩
  · rintro ⟨ρ,ry,xr⟩
    obtain ⟨i,ib,t,G,Y₀,D₀,K,V,e⟩ := (im ρ).mp ry
    exact ⟨i,ib,t,ρ,G,Y₀,D₀,K,V,e,xr⟩
  · rintro ⟨i,ib,t,ρ,G,Y₀,D₀,K,V,e,xr⟩
    exact ⟨ρ,(im ρ).mpr ⟨i,ib,t,G,Y₀,D₀,K,V,e⟩,xr⟩

end History

end Erdos739.Direct.Ladder
