module

public import Erdos739.FusionCollect

@[expose] public section

/-! # The club for a mark at the supremum

Close the set of previous lengths by taking all cuts η such that each
point below η lies below a previous length at most η. At the first index
whose length passes η, the union of all earlier lengths is exactly η. -/

namespace Erdos739.Direct.Fusion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M} {Z : M.Models ZFC}
  {α β γ δ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {F i j k ρ σ η A P D U V Y L c₀ : M.Domain}

set_predicate Boundary / boundary_m (F β η) in M :=
  ⟪∀ y ∈ η, ∃ j ∈ β, Reached(F,j,y) ∧ ¬ Reached(F,j,η)⟫

namespace Chain
variable (h : Chain Z d H α F β) (ok : d.Valid Z)
include h
variable (dl : M.mem δ d.L) (cut : CutPoint F β δ)
include cut

/-- The closure is unbounded even if the lengths have large jumps. -/
theorem boundary_club (lim : M.IsLimitOrdinal δ) (ok : d.Valid Z) :
    ∃ C, Oc_club_d δ C ∧ ∀ η, M.mem η C → Boundary F β η := by
  have zf := ZFC.models_zf_l Z
  obtainₛ C, spec := ⟪η ∈ δ | Boundary(F,β,η)⟫
  refine ⟨C,⟨⟨fun η hc => ((spec η).mp hc).1,?_⟩,?_⟩,fun _ hc => ((spec _).mp hc).2⟩
  · intro η hd acc
    refine (spec η).mpr ⟨hd,fun y hy => ?_⟩
    obtain ⟨t,te,yt,tc⟩ := acc.2 y hy
    obtain ⟨j,jb,yj,nt⟩ := ((spec t).mp tc).2 y yt
    refine ⟨j,jb,yj,fun hj => ?_⟩
    obtain ⟨p,jp,ep⟩ := reached_iff.mp hj
    have op := ok.params.lambda.1.mem (h.valid ⟨j,jp⟩).graph.1
    exact nt ((h.reached jp).mpr (op.transitive η ep t te))
  · intro y yd
    obtain ⟨p,⟨i,ip⟩,yp⟩ := (h.cut_iff cut y).mp yd
    obtain ⟨a,succ⟩ := (h.valid ⟨i,ip⟩).graph.2.1
    have ad := h.subset cut ⟨i,ip⟩ _ succ.predecessor_mem
    refine ⟨p.graph.length,(spec _).mpr ⟨Q.succ_lt zf lim ad succ,fun t tp => ?_⟩,yp⟩
    exact ⟨i,h.index ip,(h.reached ip).mpr tp,
      fun e => KP.mem_irrefl_d (ZF.modelsKP zf) _ ((h.reached ip).mp e)⟩

include ok dl

/-- Even when the ground model is externally ill-founded, Separation
and Foundation inside it give the first length passing η. -/
theorem boundary_cut (ed : M.mem η δ) (bd : Boundary F β η) :
    ∃ i p, At F i p ∧ CutPoint F i η := by
  have zf := ZFC.models_zf_l Z
  obtainₛ X, spec := ⟪i ∈ β | Reached(F,i,η)⟫
  obtain ⟨j,jb,rj⟩ := (cut η).mp ed
  obtain ⟨i,ix,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
    (show ∃ i, M.mem i X from ⟨j,(spec j).mpr ⟨jb,rj⟩⟩)
  obtain ⟨ib,ri⟩ := (spec i).mp ix
  obtain ⟨p,ip,ep⟩ := reached_iff.mp ri
  refine ⟨i,p,ip,fun y => ?_⟩
  constructor
  · intro ye
    obtain ⟨k,kb,yk,ne⟩ := bd y ye
    obtain ⟨q,kq,_⟩ := reached_iff.mp yk
    rcases h.seq.1.compare_eq_l Z.1 kb ib with eq | ki | ik
    · exact (ne (eq.symm ▸ ri)).elim
    · exact ⟨k,ki,yk⟩
    · exact (ne ((h.reached kq).mpr ((h.mono ik ip kq).1.1 η ep))).elim
  · rintro ⟨k,ki,yk⟩
    obtain ⟨q,kq,yq⟩ := reached_iff.mp yk
    have nq : ¬ M.mem η q.graph.length :=
      fun eq => least k ((spec k).mpr ⟨h.index kq,(h.reached kq).mpr eq⟩) ki
    have od := ok.params.lambda.1.mem dl
    rcases od.compare_eq_l Z.1 (h.subset cut ⟨k,kq⟩ _ yq) ed with eq | ye | ey
    · exact (nq (eq ▸ yq)).elim
    · exact ye
    · exact (nq ((ok.params.lambda.1.mem (h.valid ⟨k,kq⟩).graph.1).transitive y yq η ey)).elim

theorem mark_club (lim : M.IsLimitOrdinal δ) :
    ∃ C, Oc_club_d δ C ∧ ∀ η, M.mem η C → ∃ p, Along F p ∧ Blank p η := by
  obtain ⟨C,club,spec⟩ := h.boundary_club cut lim ok
  refine ⟨C,club,fun η hc => ?_⟩
  obtain ⟨i,p,ip,pt⟩ := h.boundary_cut ok dl cut (club.1.1 η hc) (spec η hc)
  exact ⟨p,⟨i,ip⟩,h.reserve ip pt⟩

end Chain

end Erdos739.Direct.Fusion
