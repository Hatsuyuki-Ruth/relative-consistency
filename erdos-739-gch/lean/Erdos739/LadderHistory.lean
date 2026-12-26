module

public import Erdos739.LadderFormula

@[expose] public section

/-! # Internal histories and the inputs at a limit cut

At a nonzero limit the starting layer must contain the record of the
previous tops at the supremum of the preceding graph lengths. We
insert the record before selecting the next top, as required by (8). -/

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

set_predicate PreviousTop / previousTop_m (F i x) in M :=
  ⟪∃ j ∈ i, ∃ ρ A P D K V, Prior(F,j,x,ρ,A,P,D,K,V)⟫

set_predicate Reached / reached_m (F i x) in M :=
  ⟪∃ j ∈ i, ∃ t ρ A P D K V, Prior(F,j,t,ρ,A,P,D,K,V) ∧ x ∈ ρ⟫

set_predicate Recorded / recorded_m (F i ρ D) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(i) → ∃ η ∈ ρ,
    (∀ x, x ∈ η ↔ Reached(F,i,x)) ∧ ∀ x, entry_sat_l(x,η,D) ↔ PreviousTop(F,i,x)⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate StartCode / startCode_m[𝒞]
    (ω θ L E z b N H α B R π root γ X F i ρ A P D K V) in M using I :=
  ⟪LayerCode(ω,θ,L,E,z,b,N,H,α,B,R,π,root,X,i,ρ,A,P,D,K,V) ∧ γ ∈ ρ ∧
    (∀ j ∈ i, ∀ t β G S Y J W, Prior(F,j,t,β,G,S,Y,J,W) → Grows(β,G,S,Y,J,W,ρ,A,P,D,K,V)) ∧
    Recorded(F,i,ρ,D)⟫

set_predicate Step / step_m[𝒞]
    (ω θ L E z b₀ N H α B R b τ P π tags J D root γ X one F w) in M using I :=
  ⟪∃ i j ρ A A₀ D₀ K V t β G S Y K₀ V₀, Formula.satisfies_isDomain_iff(i,F) ∧
    Formula.satisfies_isSuccessor_iff(j,i) ∧
    StartCode(ω,θ,L,E,z,b₀,N,H,α,B,R,π,root,γ,X,F,i,ρ,A,A₀,D₀,K,V) ∧
    Output(w,t,β,G,S,Y,K₀,V₀) ∧
    RoundCode(ω,θ,L,E,z,b₀,N,H,α,B,R,b,τ,P,π,tags,J,D,root,X,i,j,one,
      ρ,A,A₀,D₀,K,V,t,β,G,S,Y,K₀,V₀)⟫

end

def At (F i t : M.Domain) (A : Q.State M) (K V : M.Domain) : Prop :=
  Prior F i t A.length A.graph A.labels A.records K V

def Extends (Z : M.Models ZFC) (A : Q.State M) (K V : M.Domain)
    (A' : Q.State M) (K₀ V₀ : M.Domain) : Prop :=
  Grows (pairs Z) A.length A.graph A.labels A.records K V
    A'.length A'.graph A'.labels A'.records K₀ V₀

structure Start (Z : M.Models ZFC) (setup : Setup M)
    (H α B R π root γ X F i : M.Domain) (A : Q.State M) (K V : M.Domain) : Prop where
  layer : Layer Z setup H α B R π root X i A K V
  past : M.mem γ A.length
  le : ∀ {j t A' K₀ V₀}, M.mem j i → At F j t A' K₀ V₀ → Extends Z A' K₀ V₀ A K V
  records : Recorded F i A.length A.records

theorem start_iff : StartCode (pairs Z) setup.ω setup.θ setup.L setup.E setup.z setup.b
    setup.N H α B R π root γ X F i A.length A.graph A.labels A.records K V ↔
    Start Z setup H α B R π root γ X F i A K V := by
  constructor
  · rintro ⟨h,gl,le,rec'⟩
    exact ⟨layer_iff.mp h,gl,fun ji => le _ ji _ _ _ _ _ _ _,rec'⟩
  · intro s
    exact ⟨layer_iff.mpr s.layer,s.past,
      fun j ji t β G S Y J W => s.le (A' := ⟨β,G,S,Y⟩) (t := t) (K₀ := J) (V₀ := W) ji,s.records⟩

def History (Z : M.Models ZFC) (setup : Setup M)
    (H α B R b τ P π tags J D root γ X one F β : M.Domain) : Prop :=
  M.IsRecursiveSequence (pairs Z) (Step (pairs Z) setup.ω setup.θ setup.L setup.E setup.z
    setup.b setup.N H α B R b τ P π tags J D root γ X one) F β

theorem Start.next
    (s : Start Z setup H α B R π root γ X F i A K V)
    (dom : M.IsDomainOf (pairs Z) i F) (succ : M.SuccessorOf j i)
    (h : Round Z setup H α B R b τ P π tags J D root X i j one A K V t A' K₀ V₀) :
    ∃ w, Step (pairs Z) setup.ω setup.θ setup.L setup.E setup.z
      setup.b setup.N H α B R b τ P π tags J D root γ X one F w := by
  obtain ⟨a,ca⟩ := (State.mk A' K₀ V₀).code_exists (ZFC.models_zf_l Z)
  obtain ⟨w,code⟩ := (pairs Z).total t a
  exact ⟨w,i,j,A.length,A.graph,A.labels,A.records,K,V,t,A'.length,A'.graph,A'.labels,
    A'.records,K₀,V₀,dom,succ,start_iff.mpr s,⟨a,code,ca⟩,round_iff.mpr h⟩

end Erdos739.Direct.Ladder
