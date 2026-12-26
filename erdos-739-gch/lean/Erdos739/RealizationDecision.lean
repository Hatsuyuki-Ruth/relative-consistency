module

public import Erdos739.RealizationPrefix

@[expose] public section

/-! # Decide the next guess before attaching its column -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {p : State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ η e f : M.Domain}

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

/-- Make the decision inside the earlier order. Its code is unchanged
under the inclusion into the full order. -/
theorem decide_at (xa : M.mem ξ α) (hp : p.Valid (pairs Z) setup H ξ) (cp : p.Code e) :
    ∃ v, ∃ q : State M, ∃ σ k, q.Code v ∧ q.Valid (pairs Z) setup H ξ ∧ q.Extends (pairs Z) p ∧
      Entry_d M ξ σ setup.N ∧ M.mem k setup.θ ∧ Nentry_d B R setup.z setup.b σ δ k v := by
  obtain ⟨C,S,slot,O⟩ := run.order_at xa
  obtain ⟨σ,xs⟩ := run.name_at xa
  obtain ⟨_,_,cs,ct,fn⟩ := run.names.2 ξ σ xs C S slot
  obtain ⟨db,dn,top⟩ := run.base.top O
  obtain ⟨eb,en⟩ := O.pack run.base.toValid cp hp
  obtain ⟨v,ve,k,kt,dk⟩ := old_value_dense_l O.order (ZFC.models_zf_l Z) fn db
    (below_refl_l O.order db dn) cs ct run.bd.dl e ⟨eb,en,top _ eb⟩
  obtain ⟨q,cq,hq⟩ := O.unpack ve.1 ve.2.1
  obtain ⟨_,cut⟩ := run.stage.restriction O run.base (run.oa.mem xa) (run.oa.transitive ξ xa)
  exact ⟨v,q,σ,k,cq,hq,O.le run.base.toValid cq cp ve.2.2,xs,kt,
    (cut.entry (cut.fixes ve.1 ve.2.1) fn.2.2.1).mpr (entry_iff_value.mpr dk)⟩

/-- A completion through ξ is available in M. If ξ has no label,
we keep the same prefix without deciding any more values. -/
theorem next_answers (xa : M.mem ξ α) (succ : M.SuccessorOf η ξ)
    (pre : Prefix Z setup H B R π δ F f K A ξ e p) :
    ∃ v q u, Prefix Z setup H B R π δ F f K A ξ v q ∧ q.Extends (pairs Z) p ∧
      M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ ∧
      Follows B R setup.z setup.b setup.N π δ η v u := by
  have sub := run.oa.transitive ξ xa
  by_cases lab : ∃ j, Entry_d M ξ j π
  case neg =>
    obtain ⟨eb,en⟩ := run.pos pre.code pre.valid sub
    obtain ⟨u,hu,answers⟩ := run.complete_answers eb en (run.known pre)
    refine ⟨e,p,u,pre,pre.valid.refl,hu,?_⟩
    intro ζ ze j σ k zj
    rcases (succ ζ).mp ze with zx | eq
    · exact answers ζ zx j σ k zj
    · exact (lab ⟨j,Z.1.eq_of_same_members ζ ξ eq ▸ zj⟩).elim
  obtain ⟨v,q,σ,k,cq,hq,le,xs,kt,val⟩ := run.decide_at xa pre.valid pre.code
  have next := run.prefix_lower pre sub hq cq le
  obtain ⟨vb,vn⟩ := run.pos cq hq sub
  have known : Known setup B R π δ η v := by
    intro ζ ze j zj
    rcases (succ ζ).mp ze with zx | eq
    · obtain ⟨l,lt,ν,nx,σ',nj,ns,dl⟩ := run.known next ζ zx j zj
      exact ⟨l,lt,ν,(succ ν).mpr (.inl nx),σ',nj,ns,dl⟩
    · have same := Z.1.eq_of_same_members ζ ξ eq
      subst ζ
      exact ⟨k,kt,ξ,succ.predecessor_mem,σ,zj,xs,val⟩
  obtain ⟨u,hu,follow⟩ := run.complete_answers vb vn known
  exact ⟨v,q,u,next,le,hu,follow⟩

end Run

end Erdos739.Direct.Ladder
