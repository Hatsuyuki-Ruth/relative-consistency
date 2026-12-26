module

public import Erdos739.MatrixDecisions
public import YesMetaZFC.Model.SetTheory.TransfiniteChoice

@[expose] public section

/-! # Choosing names while building the direct orders

The defining formula computes the order at ξ from the names before ξ.
It requests the assigned matrix name if that name is already typed at
this stage. Otherwise we can choose a constant map. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {Z : M.Models ZFC}
  {α β γ δ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
  {F i j k ρ σ η A P D U V Y L θ ω E Λ C S t p q : M.Domain}

set_predicate Typed / typed_m (B R z L θ b τ) in M :=
  ⟪∃ s t, check_sat_l(b,L,s) ∧ check_sat_l(b,θ,t) ∧ fn_name_sat_l(B,R,z,b,s,t,τ)⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate Orders / orders_m[𝒞] (ω θ L E z b N Λ H) in M using I :=
  ⟪(∃ γ, Formula.satisfies_isSuccessor_iff(γ,Λ) ∧ Formula.satisfies_isOrdinal_iff(γ) ∧
      Formula.satisfies_isFunction_iff(H) ∧ Formula.satisfies_isDomain_iff(γ,H)) ∧
    ∀ α, (Formula.satisfies_extensionalEq_iff_eq(α,Λ) ∨ α ∈ Λ) →
      ∃ B R, AtStage(H,α,B,R) ∧ Presents(ω,θ,L,E,z,b,N,H,α,B,R)⟫

set_predicate Pick / pick_m[𝒞] (L θ z b J U ξ B R τ) in M using I :=
  ⟪Typed(B,R,z,L,θ,b,τ) ∧ ∀ F σ, Assigned(J,U,ξ,F) → MatrixName(b,F,σ) →
    Typed(B,R,z,L,θ,b,σ) → Formula.satisfies_extensionalEq_iff_eq(σ,τ)⟫

set_predicate NameStep / nameStep_m[𝒞] (ω θ L E z b J U N τ) in M using I :=
  ⟪∃ ξ H B R, Formula.satisfies_isDomain_iff(ξ,N) ∧ Orders(ω,θ,L,E,z,b,N,ξ,H) ∧
    AtStage(H,ξ,B,R) ∧ Pick(L,θ,z,b,J,U,ξ,B,R,τ)⟫

end

theorem orders_iff :
    Orders (pairs Z) d.ω d.θ d.L d.E d.z d.b d.N Λ H ↔ Tower Z d Λ H :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.seq,h.has⟩⟩

namespace Plan
variable (plan : Plan Z d Λ J U) (all : ∀ N, Base Z (d.names N))
  (ct : ∃ e : Nat → M.Domain, Function.Surjective e)
include plan all ct

theorem pick (O : Stage (pairs Z) (d.names N) H ξ B R) :
    ∃ τ, Pick (pairs Z) d.L d.θ d.z d.b J U ξ B R τ := by
  by_cases has : ∃ F σ, Assigned J U ξ F ∧ MatrixName (pairs Z) d.b F σ ∧
      MapName M B R d.z d.L d.θ d.b d.b σ
  · obtain ⟨F,σ,atF,code,typed⟩ := has
    refine ⟨σ,typed,fun T τ atT raw _ => ?_⟩
    have eq := plan.unique atT atF
    subst T
    exact raw.unique Z.1 code
  · obtain ⟨τ,typed⟩ := default_map O (all N) ct
    exact ⟨τ,typed,fun F σ atF code h => (has ⟨F,σ,atF,code,h⟩).elim⟩

theorem step (seq : M.IsSequenceOfLength (pairs Z) N ξ) :
    ∃ τ, NameStep (pairs Z) d.ω d.θ d.L d.E d.z d.b J U N τ := by
  obtain ⟨H,tower⟩ := recursive_orders (all N).toValid seq.1
  obtain ⟨B,R,slot,O⟩ := tower.has ξ (.inl rfl)
  obtain ⟨τ,choice⟩ := plan.pick all ct O
  exact ⟨τ,ξ,H,B,R,seq.2.2,orders_iff.mpr tower,slot,choice⟩

theorem recurse (ol : M.IsOrdinal Λ) :
    ∃ N, M.IsRecursiveSequence (pairs Z)
      (NameStep (pairs Z) d.ω d.θ d.L d.E d.z d.b J U) N Λ := by
  let env := (((((((⟨fun _ => d.ω,fun _ => d.ω⟩ : Env M 1).push d.θ).push d.L).push d.E).push
    d.z).push d.b).push J).push U
  let φ : BinarySchema 8 :=
    {code := closedₛ (nameStep_m kpair_convention_l (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat N τ : φ.denote env N τ ↔ NameStep (pairs Z) d.ω d.θ d.L d.E d.z d.b J U N τ :=
    readₛ nameStep_sat_l (pairs Z) Z.1 ..
  obtain ⟨N,seq,steps⟩ := ZFC.transfinite_dependent_choice_l (pairs Z) Z
    (all d.N).params.omega ol φ env (by
      intro i g _ rs
      obtain ⟨τ,choice⟩ := plan.step all ct rs.1
      exact ⟨τ,(sat g τ).mpr choice⟩)
  refine ⟨N,seq,fun i il τ it => ?_⟩
  obtain ⟨g,rest,h⟩ := steps i il τ it
  exact ⟨g,rest,(sat g τ).mp h⟩

end Plan

end Erdos739.Direct
