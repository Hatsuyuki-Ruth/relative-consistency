module

public import Erdos739.RealizationColour

@[expose] public section

/-! # Equation (4) at the last vertex and on every older edge -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {p : State M} {A' : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ η i T V K₀ t a f u e c W C S' σ w x y : M.Domain}

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

variable (af : Entry_d M a f P) (xk : M.mem ξ K) (succ : M.SuccessorOf η ξ)
  (pre : Prefix Z setup H B R π δ F f K A ξ e p)
  (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
  (answers : Follows B R setup.z setup.b setup.N π δ η e u)
include af xk succ pre hu answers

theorem row_cone (out : At F i t A' K₀ V) (row : RowAt V f u T)
    (cone : p.Cone (pairs Z) ξ w) : (State.mk A' K₀ T).Cone (pairs Z) ξ w := by
  have xa := run.bd.sub ξ xk
  exact cone.weaken (pre.graph.trans (run.bd.joined.le out))
    (run.preserves pre (run.oa.mem xa) af (run.oa.transitive ξ xa)
      (fun j jx => (succ j).mpr (.inl jx)) hu answers out row)

variable (plan : Planned Z setup A π δ F Y f u ξ c W)
  (slot : AtStage H ξ C S') (xs : Entry_d M ξ σ setup.N)
  (wc : M.mem w C) (wn : w ≠ setup.z) (cone : p.Cone (pairs Z) ξ w)
include plan slot xs wc wn cone

/-- Only a labelled column can give both ends of a ladder edge the same colour.
The earlier decision at the chosen top and the new one at δ
hold at the same condition in the earlier order. -/
theorem ladder_edge (edge : Entry_d M x δ A.graph) (eq : SameValue (pairs Z) W x δ) :
    AgreesAt C S' setup.z setup.b σ x δ w := by
  have xy := ((run.bd.joined.edge x).mp edge).2
  obtain ⟨l,xl,dl⟩ := eq
  have same := plan.app.1.1.2 _ _ _ dl plan.app.2.1
  subst l
  obtain ⟨j,xj,jc⟩ := plan.choice.resolve_right fun miss => miss.1.2.2 x xy xl
  obtain ⟨k,_,jk⟩ := hu.2.2 _ (run.label.2.1 _ _ xj).2
  obtain ⟨i,it,ρ,G,L',D',K',V',atI⟩ := (run.bd.tops x).mp xy
  obtain ⟨_,_,_,_,t,A',K₀,V,_,_,out,step⟩ := run.h.read it
  have sameTop := (At.unique (A := ⟨ρ,G,L',D'⟩) run.h.1.2.1 atI out).1
  subst t
  obtain ⟨T,row⟩ := step.layer.row run.all af hu
  obtain ⟨g,xg⟩ := ((step.layer.legal row).family.2.1 ξ).mp (run.present out xj)
  have xr := run.h.top_mem run.all run.base.toValid run.profiles out
  have xc := ((plan.app.restriction run.bd run.h out row xg).2 x c).mpr ⟨xr,xl⟩
  have atX := step.answers row ξ j c k g xj jc jk xg xc C S' σ slot xs w wc wn
    (run.row_cone af xk succ pre hu answers out row cone)
  have xa := run.bd.sub ξ xk
  obtain ⟨eb,en⟩ := run.pos pre.code pre.valid (run.oa.transitive ξ xa)
  obtain ⟨bb,_,top⟩ := run.base.top run.stage
  obtain ⟨_,_,_,_,fn⟩ := run.names.2 ξ σ xs C S' slot
  have atY := projected_answer run.stage (run.tower.sound slot) run.base run.oa xa pre.code
    bb ⟨eb,en,top e eb⟩ fn.2.2.1 (answers ξ succ.predecessor_mem j σ k xj xs jk) wc wn cone
  exact ⟨k,atX,atY⟩

theorem rule (edge : Entry_d M x y A.graph) (eq : SameValue (pairs Z) W x y) :
    Decide C S' setup.z setup.b σ x y w := by
  rcases run.bd.joined.split (run.bd.joined.edgeLen edge) with yd | rfl
  · obtain ⟨_,_,_,_,_,out,xi,yp⟩ := run.h.together run.bd xk yd
    obtain ⟨_,_,layer⟩ := run.h.layer_at out
    obtain ⟨T,row⟩ := layer.row run.all af hu
    have hp := layer.legal row
    obtain ⟨g,xg⟩ := (hp.family.2.1 ξ).mp xi
    have old := (((run.bd.joined.le out).2 y yp).1 x).mp edge
    have xp := (run.base.params.lambda.1.mem hp.graph.1).transitive y yp x
      (hp.graph.ladders.1 _ _ old).2.1
    have r := plan.app.restriction run.bd run.h out row xg
    obtain ⟨l,xl,yl⟩ := eq
    exact hp.rule ξ g xg x y old ⟨l,(r.2 x l).mpr ⟨xp,xl⟩,(r.2 y l).mpr ⟨yp,yl⟩⟩
      C S' σ slot xs w wc wn (run.row_cone af xk succ pre hu answers out row cone)
  · exact ⟨w,below_refl_l (run.tower.sound slot).order wc wn,
      run.ladder_edge af xk succ pre hu answers plan slot xs wc wn cone edge eq⟩

end Run

end Erdos739.Direct.Ladder
