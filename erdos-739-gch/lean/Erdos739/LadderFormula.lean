module

public import Erdos739.LadderSuccessor

@[expose] public section

/-! # First-order code for a layer and its successor

The recorded output consists of the new top and a packed graph,
support and family of tables. The starting layer can remain an
existential witness of the step relation. -/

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

set_predicate Output / output_m (w t ρ A P D K V) in M :=
  ⟪∃ y, kpair0_sat_l(w,t,y) ∧ Pack(y,ρ,A,P,D,K,V)⟫

set_predicate Prior / prior_m (F i t ρ A P D K V) in M :=
  ⟪∃ w, entry_sat_l(i,w,F) ∧ Output(w,t,ρ,A,P,D,K,V)⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate LayerCode / layerCode_m[𝒞] (ω θ L E z b N H α B R π root X i ρ A P D K V) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(V) ∧ Formula.satisfies_isDomain_iff(X,V) ∧
    (∀ f u T, RowAt(V,f,u,T) → Legal(ω,θ,L,E,z,b,N,H,α,ρ,A,P,D,K,T)) ∧
    (∀ f u T, RowAt(V,f,u,T) → ∃ w, Pack(w,ρ,A,P,D,K,T) ∧ below_sat_l(B,R,z,w,root)) ∧
    ∀ f u T g v U ξ, RowAt(V,f,u,T) → RowAt(V,g,v,U) → CopyAt(π,i,ξ,f,u,g,v) →
      ∀ F, entry_sat_l(ξ,F,T) ↔ entry_sat_l(ξ,F,U)⟫

set_predicate Grows / grows_m[𝒞] (ρ A P D K V β G S Y J W) in M using I :=
  ⟪Q.Stronger(β,G,S,Y,ρ,A,P,D) ∧ K ⊆ J ∧ ∀ f u T U,
    RowAt(V,f,u,T) → RowAt(W,f,u,U) → Preserves(ρ,T,U)⟫

set_predicate AnswerCode / answerCode_m[𝒞] (z b N H π t β G S Y U f u) in M using I :=
  ⟪∀ ξ j c k F, entry_sat_l(ξ,j,π) → entry_sat_l(j,c,f) → entry_sat_l(j,k,u) →
    entry_sat_l(ξ,F,U) → entry_sat_l(t,c,F) → ∀ B R σ, AtStage(H,ξ,B,R) →
      entry_sat_l(ξ,σ,N) → ∀ w ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(w,z) →
        BelowCut(ξ,β,G,S,Y,U,w) → nentry_sat_l(B,R,z,b,σ,t,k,w)⟫

set_predicate HitCode / hitCode_m[𝒞] (L θ B R z b τ P tags J D i t β G S Y K V) in M using I :=
  ⟪∀ f u U d s w k m, RowAt(V,f,u,U) → Expected(P,L,θ,f,u,d,s,w,k) →
    (∃ X Y W, pairIn(d,X,tags) ∧ pairIn(s,Y,X) ∧ pairIn(w,W,Y) ∧ pairIn(k,m,W)) →
    d ∈ i → Scheduled(J,D,i,f,u,m) →
      ∃ e, Pack(e,β,G,S,Y,K,U) ∧ nentry_sat_l(B,R,z,b,τ,t,k,e)⟫

set_predicate RoundCode / roundCode_m[𝒞]
    (ω θ L E z b₀ N H α B R b τ P π tags J D root X i j one
      ρ A A₀ D₀ K V t β G S Y K₀ V₀) in M using I :=
  ⟪LayerCode(ω,θ,L,E,z,b₀,N,H,α,B,R,π,root,X,j,β,G,S,Y,K₀,V₀) ∧
    (∃ l, ρ ∈ l ∧ entry_sat_l(t,l,S)) ∧ Grows(ρ,A,A₀,D₀,K,V,β,G,S,Y,K₀,V₀) ∧
    (∀ f u U, RowAt(V₀,f,u,U) → AnswerCode(z,b₀,N,H,π,t,β,G,S,Y,U,f,u)) ∧
    (∀ f u U ξ F c, RowAt(V₀,f,u,U) → ξ ∈ K → entry_sat_l(ξ,F,U) →
      entry_sat_l(t,c,F) → Formula.satisfies_extensionalEq_iff_eq(c,one) ∨ c ∈ E) ∧
    HitCode(L,θ,B,R,z,b,τ,P,tags,J,D,i,t,β,G,S,Y,K₀,V₀)⟫

end

theorem layer_iff : LayerCode (pairs Z) setup.ω setup.θ setup.L setup.E setup.z setup.b setup.N
    H α B R π root X i A.length A.graph A.labels A.records K V ↔
    Layer Z setup H α B R π root X i A K V := by
  constructor
  · rintro ⟨fn,dom,legal,below,dep⟩
    exact ⟨fn,dom,fun {_ _ _} => legal _ _ _,fun {_ _ _} => below _ _ _,
      fun {_ _ _ _ _ _ _} => dep _ _ _ _ _ _ _⟩
  · intro h
    exact ⟨h.fn,h.dom,fun _ _ _ => h.legal,fun _ _ _ => h.below,fun _ _ _ _ _ _ _ => h.dep⟩

theorem round_iff : RoundCode (pairs Z) setup.ω setup.θ setup.L setup.E setup.z setup.b setup.N
    H α B R b τ P π tags J D root X i j one A.length A.graph A.labels A.records K V t
    A'.length A'.graph A'.labels A'.records K₀ V₀ ↔
    Round Z setup H α B R b τ P π tags J D root X i j one A K V t A' K₀ V₀ := by
  constructor
  · rintro ⟨next,top,⟨graph,supp,ext⟩,ans,lim,hit⟩
    refine ⟨layer_iff.mp next,top,graph,supp,fun p q => ⟨graph,ext _ _ _ _ p q⟩,
      fun row => ans _ _ _ row,fun row => lim _ _ _ _ _ _ row,?_⟩
    intro f u U r m row due
    exact hit f u U r.d r.s r.w r.k m row ⟨due.1,due.2.1⟩ due.2.2.1 due.2.2.2.1 due.2.2.2.2
  · intro h
    refine ⟨layer_iff.mpr h.layer,h.top,⟨h.graph,h.support,fun _ _ _ _ p q => (h.extend p q).2⟩,
      fun _ _ _ row => h.answers row,fun _ _ _ _ _ _ => h.limited,?_⟩
    intro f u U d s w k m row expect tag di sched
    exact h.hit (r := ⟨d,s,w,k⟩) (m := m) row ⟨expect.1,expect.2,tag,di,sched⟩

end Erdos739.Direct.Ladder
