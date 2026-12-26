module

public import Erdos739.LadderRecursion

@[expose] public section

/-! # Recovering all selected edges from a completed branch

At the final cut all chosen tops must be neighbours of y. A branch
extending the earlier rows then inherits every selected colour decision.
No assumption on the final colour of y is used here. -/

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

/-- Each realized branch extends the full history of its profile and
answers. Its graph may extend beyond y + 1. -/
def Completion (Z : M.Models ZFC) (setup : Setup M)
    (H α B R P π γ F y : M.Domain) : Prop :=
  ∀ a, M.mem a setup.L → ∀ f, Entry_d M a f P →
    ∃ u p, ∃ q : State M, M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ ∧
      q.Valid (pairs Z) setup H α ∧ q.Code p ∧ Entry_d M y γ q.graph.labels ∧
      AtVertex setup B R π y f u p q ∧
      ∀ i, M.mem i setup.θ → ∀ t A K V, At F i t A K V →
        Entry_d M t y q.graph.graph ∧
          ∀ U, RowAt V f u U → q.Extends (pairs Z) ⟨A,K,U⟩

theorem History.branches
    (h : History Z setup H α B R b τ P π tags J D root γ X one F setup.θ)
    (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (rb : M.mem root B) (all : Paths Z P setup.θ X)
    (done : Completion Z setup H α B R P π γ F y) :
    Branches Z setup B R b τ P π tags J D root γ y := by
  intro a al f af
  obtain ⟨u,p,q,hu,hq,qp,lab,atY,through⟩ := done a al f af
  refine ⟨u,p,q,hu,?_,qp,lab,atY,?_⟩
  · have it := ok.params.omega_lt (ZFC.models_zf_l Z)
    obtain ⟨_,_,_,_,t,A,K,V,_,_,atI,step⟩ := h.read it
    obtain ⟨U,row⟩ := step.layer.row all af hu
    obtain ⟨w,cw,wr⟩ := step.layer.below row
    have le := (through setup.ω it t A K V atI).2 U row
    exact below_trans_l O.order rb (O.below ok qp hq cw (step.layer.legal row) le) wr
  · intro r valid elig m _ tag i it di sched
    obtain ⟨_,_,_,_,t,A,K,V,_,_,atI,step⟩ := h.read it
    obtain ⟨U,row⟩ := step.layer.row all af hu
    obtain ⟨e,ce,tk⟩ := step.hit (r := r) (m := m) row ⟨valid,elig,tag,di,sched⟩
    have old := step.layer.legal row
    obtain ⟨ty,ext⟩ := through i it t A K V atI
    exact ⟨t,e,ty,(O.pack ok ce old).1,O.below ok qp hq ce old (ext U row),tk⟩

/-- The two limit constructions, with the same indexing set
of histories and the same prescribed colour throughout the run. -/
structure Limits (Z : M.Models ZFC) (setup : Setup M)
    (H α B R b τ P π tags J D root γ X one : M.Domain) : Prop where
  shorter : LimitSteps Z setup H α B R b τ P π tags J D root γ X one
  final : ∀ F, History Z setup H α B R b τ P π tags J D root γ X one F setup.θ →
    ∃ y, Completion Z setup H α B R P π γ F y

theorem branches_of_limits
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (graph : GraphTables M B setup.z T S)
    (map : Prep.Certified M B R setup.z b start τ setup.L setup.θ)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (diamond : FunctionalDiamond (pairs Z) D setup.θ) (pair : Pairing (pairs Z) setup.θ J)
    (all : Paths Z P setup.θ X)
    (os : M.SuccessorOf one setup.z) (ow : M.mem one setup.ω) (odd : ¬ M.mem one setup.E)
    (limits : Limits Z setup H α B R b τ P π tags J D root γ X one) :
    ∃ y, Branches Z setup B R b τ P π tags J D root γ y := by
  obtain ⟨F,h⟩ := history O base oa tower names graph map data profiles diamond pair all os ow odd
    limits.shorter
  obtain ⟨y,complete⟩ := limits.final F h
  exact ⟨y,h.branches O base.toValid data.below.1 all complete⟩

end Erdos739.Direct.Ladder
