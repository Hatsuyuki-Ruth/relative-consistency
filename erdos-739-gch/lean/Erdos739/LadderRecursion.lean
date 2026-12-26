module

public import Erdos739.LadderRestart

@[expose] public section

/-! # Internal transfinite choice for the common ladder

The construction runs through θ provided the histories at nonzero
limit cuts below θ admit the recorded extension of (8). There is no
external recursion on the ordinals of the model. -/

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

/-- Only the shorter limit cuts are included here. The final vertex
receives a ladder instead of a record. -/
def LimitSteps (Z : M.Models ZFC) (setup : Setup M)
    (H α B R b τ P π tags J D root γ X one : M.Domain) : Prop :=
  ∀ {F i}, M.mem i setup.θ → M.IsLimitOrdinal i →
    History Z setup H α B R b τ P π tags J D root γ X one F i →
      ∃ A K V, Start Z setup H α B R π root γ X F i A K V

theorem history
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (graph : GraphTables M B setup.z T S)
    (map : Prep.Certified M B R setup.z b start τ setup.L setup.θ)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (diamond : FunctionalDiamond (pairs Z) D setup.θ) (pair : Pairing (pairs Z) setup.θ J)
    (all : Paths Z P setup.θ X)
    (os : M.SuccessorOf one setup.z) (ow : M.mem one setup.ω) (odd : ¬ M.mem one setup.E)
    (limits : LimitSteps Z setup H α B R b τ P π tags J D root γ X one) :
    ∃ F, History Z setup H α B R b τ P π tags J D root γ X one F setup.θ := by
  let env := (((((((((((((((((((((⟨fun _ => setup.ω,fun _ => setup.ω⟩ : Env M 1).push
      setup.θ).push setup.L).push setup.E).push setup.z).push setup.b).push setup.N).push
      H).push α).push B).push R).push b).push τ).push P).push
      π).push tags).push J).push D).push root).push γ).push X).push one
  let φ : BinarySchema 22 :=
    {code := closedₛ (step_m kpair_convention_l
      (.bound 23) (.bound 22) (.bound 21) (.bound 20) (.bound 19) (.bound 18)
      (.bound 17) (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat F w : φ.denote env F w ↔ Step (pairs Z) setup.ω setup.θ setup.L setup.E setup.z
      setup.b setup.N H α B R b τ P π tags J D root γ X one F w :=
    readₛ step_sat_l (pairs Z) Z.1 ..
  have convert {i F} (rs : M.IsRecursiveSequence (pairs Z) (φ.denote env) F i) :
      History Z setup H α B R b τ P π tags J D root γ X one F i := by
    refine ⟨rs.1,fun j ji w jw => ?_⟩
    obtain ⟨G,rest,move⟩ := rs.2 j ji w jw
    exact ⟨G,rest,(sat G w).mp move⟩
  obtain ⟨F,rs⟩ := ZFC.transfinite_dependent_choice_l (pairs Z) Z base.params.omega
    base.params.theta.1 φ env (by
      intro i F it rs
      have beginStep : ∃ A K V, Start Z setup H α B R π root γ X F i A K V := by
        rcases rs.1.1.classify Z.1 with empty | ⟨_,_,succ⟩ | lim
        · exact Start.empty O data empty F X
        · exact (convert rs).after succ
        · exact limits it lim (convert rs)
      obtain ⟨A,K,V,s⟩ := beginStep
      obtain ⟨j,succ⟩ := KP.exists_successor (ZF.modelsKP (ZFC.models_zf_l Z)) i
      obtain ⟨t,A',K₀,V₀,step⟩ := successor O base oa tower names graph map data profiles
        diamond pair all s.layer it succ os ow odd
      obtain ⟨w,move⟩ := s.next rs.1.2.2 succ step
      exact ⟨w,(sat F w).mpr move⟩)
  exact ⟨F,convert rs⟩

end Erdos739.Direct.Ladder
