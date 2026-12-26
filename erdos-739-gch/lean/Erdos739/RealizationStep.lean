module

public import Erdos739.RealizationAttach

@[expose] public section

/-! # One full step of the stage-order recursion in §7 -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {p : State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ η a f u e c W : M.Domain}

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

variable (af : Entry_d M a f P) (xk : M.mem ξ K) (succ : M.SuccessorOf η ξ)
  (pre : Prefix Z setup H B R π δ F f K A ξ e p)
  (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
  (answers : Follows B R setup.z setup.b setup.N π δ η e u)
include af xk pre

include succ hu answers in
/-- Decisions may have lengthened the graph. Extend (11) properly
beyond the successor length of the common graph before inserting it. -/
theorem install (plan : Planned Z setup A π δ F Y f u ξ c W) :
    ∃ v, ∃ q : State M, q.Code v ∧ q.Valid (pairs Z) setup H α ∧ q.Extends (pairs Z) p ∧
      (∀ i, M.mem i q.support → M.mem i ξ ∨ i = ξ) ∧
      Installed (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f v q.table ξ := by
  have ok := run.base.toValid
  have xa := run.bd.sub ξ xk
  have sub := run.oa.transitive ξ xa
  have app := plan.app
  have om := app.omits run.bd run.h ok run.ow run.all af hu xk
  obtain ⟨G,fn,rest,proper,omit'⟩ := Q.extend_column ok.params run.bd.valid pre.valid.graph
    pre.graph app.1 om
  have old {x y} (edge : Entry_d M x y p.graph.graph) (same : SameValue (pairs Z) G x y) :
      Entry_d M x y A.graph ∧ SameValue (pairs Z) W x y := by
    have ya : M.mem y A.length := Classical.byContradiction fun ny => proper x y ny edge same
    have orig := ((pre.graph.2 y ya).1 x).mp edge
    have xl := (ok.params.lambda.1.mem run.bd.valid.1).transitive y ya x
      (run.bd.valid.ladders.1 _ _ orig).2.1
    obtain ⟨k,xv,yv⟩ := same
    exact ⟨orig,k,(rest.2 _ _).mpr ⟨xl,xv⟩,(rest.2 _ _).mpr ⟨ya,yv⟩⟩
  obtain ⟨q,hq,le,bound,xG⟩ := attach ok run.oa xa pre.valid fn
    (fun y _ U row => omit' y U (.inr row)) (by
      intro x y edge same C S σ slot xs w wc wn cone
      obtain ⟨xy,eq⟩ := old edge same
      exact run.rule af xk succ pre hu answers plan slot xs wc wn cone xy eq)
  obtain ⟨v,cq⟩ := q.code_exists (ZFC.models_zf_l Z)
  have ve := run.stage.below ok cq hq pre.code (pre.valid.incl sub) le
  have eb := (run.pos pre.code pre.valid sub).1
  refine ⟨v,q,cq,hq,le,bound,η,u,G,succ,hu,run.follows_lower eb ve answers,xG,?_,?_⟩
  · obtain ⟨D',col,r⟩ := app.2.2
    exact fun x k cell => ((rest.2 _ _).mp ((r.2 _ _).mp ((col.2 x k).mpr cell)).2).2
  · intro j k xj jk
    have eq := plan.labelled j k xj jk
    subst k
    exact ((rest.2 δ c).mp app.2.1).2

theorem advance :
    ∃ v, ∃ q : State M, q.Code v ∧ q.Valid (pairs Z) setup H α ∧ q.Extends (pairs Z) p ∧
      (∀ i, M.mem i q.support → M.mem i ξ ∨ i = ξ) ∧
      Installed (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f v q.table ξ := by
  obtain ⟨η,succ⟩ := KP.exists_successor (ZF.modelsKP (ZFC.models_zf_l Z)) ξ
  obtain ⟨v,q,u,next,le,hu,answers⟩ := run.next_answers (run.bd.sub ξ xk) succ pre
  obtain ⟨c,W,plan⟩ := run.plan af hu xk
  obtain ⟨w,s,cs,hs,sq,bound,ins⟩ := run.install af xk succ next hu answers plan
  exact ⟨w,s,cs,hs,sq.trans le,bound,ins⟩

end Run

end Erdos739.Direct.Ladder
