module

public import Erdos739.LadderTransition

@[expose] public section

/-! # The successor invariants of §6

A request is due when it is positive, eligible and scheduled at this
index. Distinct full pairs may be due at the same step, but they must
have matching visible prefixes and exactly the same request. -/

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

def Due (Z : M.Models ZFC) (P L θ tags J D i f u : M.Domain) (r : Request M) (m : M.Domain) : Prop :=
  r.Valid (pairs Z) P L θ ∧ r.Eligible (pairs Z) f u ∧
    r.Tagged (pairs Z) tags m ∧ M.mem r.d i ∧ Scheduled (pairs Z) J D i f u m

theorem Due.agree (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (diamond : FunctionalDiamond (pairs Z) D setup.θ) (pair : Pairing (pairs Z) setup.θ J)
    (af : Entry_d M a f P) (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (ag : Entry_d M a₀ g P) (hv : M.IsSetFunctionFromTo (pairs Z) v setup.θ setup.θ)
    (first : Due Z P setup.L setup.θ tags J D i f u r m)
    (second : Due Z P setup.L setup.θ tags J D i g v r' n) :
    r = r' ∧ AgreeBelow (pairs Z) f g i ∧ AgreeBelow (pairs Z) u v i := by
  obtain ⟨eq,pf,ans⟩ := schedule_unique diamond pair (profiles.1.row af) (profiles.1.row ag)
    hu hv first.2.2.2.1 first.2.2.2.2 second.2.2.2.2
  subst n
  exact ⟨data.decode first.2.2.1 second.2.2.1,pf,ans⟩

/-- Part (i) in the form needed to verify (4) in the realization
recursion. The corresponding prefix already forces the answers. -/
def Answers (Z : M.Models ZFC) (setup : Setup M) (H π t f u : M.Domain) (q : State M) : Prop :=
  ∀ ξ j c k F, Entry_d M ξ j π → Entry_d M j c f → Entry_d M j k u →
    Entry_d M ξ F q.table → Entry_d M t c F →
    ∀ B R σ, AtStage H ξ B R → Entry_d M ξ σ setup.N →
      ∀ w, M.mem w B → w ≠ setup.z → q.Cone (pairs Z) ξ w →
        Nentry_d B R setup.z setup.b σ t k w

structure Round (Z : M.Models ZFC) (setup : Setup M)
    (H α B R b τ P π tags J D root X i j one : M.Domain) (A : Q.State M) (K V t : M.Domain)
    (A' : Q.State M) (K₀ V₀ : M.Domain) : Prop where
  layer : Layer Z setup H α B R π root X j A' K₀ V₀
  top : Above A.length t A'
  graph : A'.Extends (pairs Z) A
  support : M.MemberSubset K K₀
  extend : ∀ {f u T U}, RowAt V f u T → RowAt V₀ f u U →
    (State.mk A' K₀ U).Extends (pairs Z) ⟨A,K,T⟩
  answers : ∀ {f u U}, RowAt V₀ f u U → Answers Z setup H π t f u ⟨A',K₀,U⟩
  limited : ∀ {f u U ξ F c}, RowAt V₀ f u U → M.mem ξ K → Entry_d M ξ F U →
    Entry_d M t c F → c = one ∨ M.mem c setup.E
  hit : ∀ {f u U r m}, RowAt V₀ f u U → Due Z P setup.L setup.θ tags J D i f u r m →
    ∃ e, (State.mk A' K₀ U).Code e ∧ Nentry_d B R setup.z b τ t r.k e

theorem Layer.some_row (h : Layer Z setup H α B R π root X i A K V)
    (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E) :
    ∃ f u T, RowAt V f u T := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨a,_,aw⟩ := ok.params.omega.1.1
  have at' := ok.params.theta.1.transitive _ (ok.params.omega_lt zf) a aw
  have al := ok.params.lambda.1.transitive _ (mem_hartogs zf ok.params.theta.1 ok.params.lambda) a at'
  obtain ⟨f,af⟩ := (profiles.1.2.1 a).mp al
  obtain ⟨u,id⟩ := ZF.exists_identityBijection zf (pairs Z) setup.θ
  exact ⟨f,u,h.row all af id.1.1⟩

theorem Transition.idle_value
    (h : Transition Z setup H α B R π root X i A K V q t one setup.z g v W V₀)
    (row : RowAt V₀ f u U) (xf : Entry_d M ξ F U) (tc : Entry_d M t c F) : c = one := by
  obtain ⟨_,_,_,cut,step⟩ := h.spliced row
  have val := (step.at_top xf).resolve_right fun a => ((cut ξ).mp a.1).1 rfl
  exact (step.family.2.2 ξ F xf).1.1.2 t c one tc val

end Erdos739.Direct.Ladder
