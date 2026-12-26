module

public import Erdos739.RealizationBound

@[expose] public section

/-! # Realizing all supported stages by internal transfinite choice -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {β N G i a f : M.Domain}

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

variable (af : Entry_d M a f P)
include af

theorem next_move (rank : Or_subset_rank_d (pairs Z) K β N)
    (ib : M.mem i β) (trace : Trace Z setup B R π δ F f N A G i) :
    ∃ v, Move (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f N
      A.length A.graph A.labels A.records G v := by
  obtain ⟨ξ,xk,xi⟩ := rank.2.1.2 i ib
  have cut := rank_cut run.oa run.bd.sub rank xi
  obtain ⟨e,p,pre,lower,blank⟩ := run.trace_bound trace cut
  obtain ⟨v,q,cq,hq,le,bound,ins⟩ := run.advance af xk pre
  obtain ⟨vb,vn⟩ := run.stage.pack run.base.toValid cq hq
  refine ⟨v,vb,vn,?_,i,ξ,trace.1.2.2,xi,?_,_,_,_,_,_,_,cq,le.1.trans pre.graph,bound,ins⟩
  · intro j w jw
    obtain ⟨wb,wn,_⟩ := trace.read jw
    obtain ⟨s,cs,hs⟩ := run.stage.unpack wb wn
    exact (run.stage.below run.base.toValid cq hq cs hs (le.trans (lower s ⟨j,w,jw,cs⟩))).2.2
  · intro k point
    exact (Fusion.reserved_iff cq).mpr ((blank k point).keep le)

theorem trace_exists (rank : Or_subset_rank_d (pairs Z) K β N) :
    ∃ G, Trace Z setup B R π δ F f N A G β := by
  let env := ((((((((((((((⟨fun _ => setup.θ,fun _ => setup.θ⟩ : Env M 1).push B).push R).push
    setup.z).push setup.b).push setup.N).push π).push δ).push F).push f).push N).push
    A.length).push A.graph).push A.labels).push A.records
  let φ : BinarySchema 15 :=
    {code := closedₛ (move_m kpair_convention_l
      (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat G v : φ.denote env G v ↔ Move (pairs Z) setup.θ B R setup.z setup.b setup.N π
      δ F f N A.length A.graph A.labels A.records G v :=
    readₛ move_sat_l (pairs Z) Z.1 ..
  have convert {i G} (rs : M.IsRecursiveSequence (pairs Z) (φ.denote env) G i) :
      Trace Z setup B R π δ F f N A G i := by
    refine ⟨rs.1,fun j ji v jv => ?_⟩
    obtain ⟨g,rest,step⟩ := rs.2 j ji v jv
    exact ⟨g,rest,(sat g v).mp step⟩
  obtain ⟨G,rs⟩ := ZFC.transfinite_dependent_choice_l (pairs Z) Z run.base.params.omega
    rank.1 φ env (by
      intro i g ib rs
      obtain ⟨v,step⟩ := run.next_move af rank ib (convert rs)
      exact ⟨v,(sat g v).mpr step⟩)
  exact ⟨G,convert rs⟩

/-- The stage bound is now α. Every index in the union support has
been processed, even if α is much larger than its order type. -/
theorem full_prefix : ∃ e p, Prefix Z setup H B R π δ F f K A α e p := by
  obtain ⟨β,N,rank⟩ := or_subset_rank_l (pairs Z) (ZFC.models_zf_l Z) run.oa run.bd.sub
  obtain ⟨G,trace⟩ := run.trace_exists af rank
  obtain ⟨e,p,pre,_⟩ := run.trace_bound trace (rank_full run.oa run.bd.sub rank)
  exact ⟨e,p,pre⟩

end Run

end Erdos739.Direct.Ladder
