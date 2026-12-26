module

public import Erdos739.RealizationTrace

@[expose] public section

/-! # Fusion at an arbitrary cut of the supported stages -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {β η N G i f : M.Domain}

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

variable (trace : Trace Z setup B R π δ F f N A G i)
  (cut : RankCut Z α K N β η i)
include trace cut

/-- All conditions, including any auxiliary columns added to decide values,
lie in Pη. This permits fusion directly in Pη. -/
theorem trace_chain : Fusion.Chain Z setup H η G i := by
  refine ⟨trace.1,cut.small run.bd.small,?_,?_,?_,?_⟩
  · intro j ji
    obtain ⟨v,jv⟩ := (trace.1.2.2 j).mp ji
    obtain ⟨_,_,_,_,_,p,_,cp,_⟩ := trace.read jv
    exact ⟨p,v,jv,cp⟩
  · rintro p ⟨j,v,jv,cp⟩
    obtain ⟨vb,vn,_,_,ξ,q,xj,cq,_,bound,_⟩ := trace.read jv
    have eq := State.Code.unique (p := p) cp cq
    subst q
    obtain ⟨s,cs,hs⟩ := run.stage.unpack vb vn
    have eq := State.Code.unique (p := p) cp cs
    subst s
    have xe := (cut.exactCut xj).mp ((trace.1.2.2 j).mpr ⟨v,jv⟩)
    refine ⟨hs.graph,?_,hs.small,hs.family,hs.rule⟩
    intro ζ zp
    rcases bound ζ zp with zx | rfl
    · exact cut.ord.transitive ξ xe ζ zx
    · exact xe
  · rintro j l p q jl ⟨v,jv,cp⟩ ⟨w,lw,cq⟩
    exact run.stage.le run.base.toValid cq cp ((trace.read lw).2.2.1 j v jl jv)
  · rintro j p k ⟨v,jv,cp⟩ point
    exact (Fusion.reserved_iff cp).mp ((trace.read jv).2.2.2.1 k point)

/-- For an empty trace take the graph (10) with no columns. Otherwise
the blank last position of Lemma 5 is above all existing graph lengths. -/
theorem trace_bound :
    ∃ e p, Prefix Z setup H B R π δ F f K A η e p ∧
      (∀ q, Fusion.Along G q → p.Extends (pairs Z) q) ∧
      ∀ k, Fusion.CutPoint G i k → Fusion.Blank p k := by
  have zf := ZFC.models_zf_l Z
  have ok := run.base.toValid
  have chain := run.trace_chain trace cut
  by_cases ne : ∃ j, M.mem j i
  · obtain ⟨d,p,point,hp,blank,lower⟩ := chain.lower ok
    obtain ⟨e,cp⟩ := p.code_exists zf
    obtain ⟨j,ji⟩ := ne
    obtain ⟨v,jv⟩ := (trace.1.2.2 j).mp ji
    obtain ⟨_,_,_,_,_,q,_,cq,graph,_⟩ := trace.read jv
    have le := lower q ⟨j,v,jv,cq⟩
    refine ⟨e,p,⟨cp,hp,le.1.trans graph,?_⟩,lower,?_⟩
    · intro ξ xe xk
      obtain ⟨l,_,xl⟩ := cut.rank.2.1.1.1.2.2 ξ xk
      obtain ⟨w,lw⟩ := (trace.1.2.2 l).mp ((cut.exactCut xl).mpr xe)
      obtain ⟨_,_,_,_,ζ,s,zl,cs,_,_,ins⟩ := trace.read lw
      have eq := cut.rank.2.1.1.2 ξ ζ l xl zl
      subst ζ
      have along : Fusion.Along G s := ⟨l,w,lw,cs⟩
      exact run.keep_installed ((chain.valid along).incl cut.sub) cs (hp.incl cut.sub)
        cp (lower s along) ins
    · intro k point'
      have eq := Z.1.eq_of_same_members k d fun x => (point' x).trans (point x).symm
      exact eq.symm ▸ blank
  · let p := State.mk A setup.z setup.z
    obtain ⟨e,cp⟩ := p.code_exists zf
    refine ⟨e,p,⟨cp,no_columns ok run.bd.valid,Q.State.Extends.refl _ _,?_⟩,?_,?_⟩
    · intro ξ xe xk
      obtain ⟨l,_,xl⟩ := cut.rank.2.1.1.1.2.2 ξ xk
      exact (ne ⟨l,(cut.exactCut xl).mpr xe⟩).elim
    · rintro q ⟨j,jq⟩
      exact (ne ⟨j,chain.index jq⟩).elim
    · intro k point
      have empty x (xk : M.mem x k) : False := by
        obtain ⟨j,ji,_⟩ := (point x).mp xk
        exact ne ⟨j,ji⟩
      obtain ⟨a,_,c⟩ := first_row zf empty run.bd.valid
      have kp := ZF.modelsKP zf
      have ord : M.IsOrdinal k := KP.ordinal_of_transitive_l kp
        (fun x hx => (empty x hx).elim) (fun x hx => (empty x hx).elim)
      exact ⟨ordinal_down_l kp ord (ok.params.lambda.1.mem run.bd.valid.1)
        (fun x hx => (empty x hx).elim) run.bd.joined.len.predecessor_mem,fun x => ⟨a x,c x⟩⟩

end Run

end Erdos739.Direct.Ladder
