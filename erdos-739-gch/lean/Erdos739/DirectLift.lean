module

public import Erdos739.DirectRestriction

@[expose] public section

/-!
# Lifting stronger conditions and checking equation (4)

For each obligation, recover an old same-colour edge at the same index.
Every earlier-stage strengthening of the new prefix then extends the
old prefix as well. This works simultaneously at all supported indices.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}

namespace State.Valid

theorem transfer (h : Valid I d H α p) (le : q.Extends I p)
    (edge : M.PairMember I x y q.graph.graph)
    (old : ∃ f, M.PairMember I ξ f p.table ∧ SameValue I f x y)
    (stage : AtStage H ξ B R) (name : Entry_d M ξ τ d.N)
    (vb : M.mem v B) (vn : v ≠ d.z) (cone : q.Cone I ξ v) :
    Decide B R d.z d.b τ x y v := by
  obtain ⟨f,hf,eq⟩ := old
  have ⟨_,_,yc⟩ := eq
  have yr := (h.family.2.2 ξ f hf).1.input_mem_of_pairMember yc
  have early := ((le.1.2 y yr).1 x).mp edge
  exact h.rule ξ f hf x y early eq B R τ stage name v vb vn
    (cone.weaken le.1 (le.2.below ξ))

variable {Z : M.Models ZFC} (ok : d.Valid Z) (h : Valid (pairs Z) d H α p)
include ok h

/-- Extend the graph and enlarge the support in a single step. All new
columns can start with proper colourings of the whole new segment. -/
theorem enlarge {a : Q.State M} (ha : a.Valid (pairs Z) d.ω d.θ d.L)
    (le : a.Extends (pairs Z) p.graph) (sub : M.MemberSubset p.support J)
    (ja : M.MemberSubset J α) (js : M.CardinalLessOrEqual (pairs Z) J d.θ) :
    ∃ q : State M, Valid (pairs Z) d H α q ∧ q.Extends (pairs Z) p ∧
      q.graph = a ∧ q.support = J := by
  obtain ⟨W,fam,keep,inh⟩ := extend_family ok.params h.graph ha le h.family sub
  let q : State M := ⟨a,J,W⟩
  have ext : q.Extends (pairs Z) p := ⟨le,keep⟩
  refine ⟨q,⟨ha,ja,js,fam,?_⟩,ext,rfl,rfl⟩
  intro i g ig x y edge eq B R τ stage name v vb vn cone
  exact h.transfer ext edge (inh i g ig x y edge eq) stage name vb vn cone

theorem change_graph {a : Q.State M} (ha : a.Valid (pairs Z) d.ω d.θ d.L)
    (le : a.Extends (pairs Z) p.graph) :
    ∃ q : State M, Valid (pairs Z) d H α q ∧ q.Extends (pairs Z) p ∧ q.graph = a := by
  obtain ⟨q,hq,ext,eq,_⟩ := h.enlarge ok ha le (fun _ => id) h.sub h.small
  exact ⟨q,hq,ext,eq⟩

/-- The lower bound on length and any chosen column index can be met
together, starting at an arbitrary positive condition. -/
theorem include_column (ia : M.mem ξ α) (xl : M.mem x d.L) :
    ∃ q : State M, Valid (pairs Z) d H α q ∧ q.Extends (pairs Z) p ∧
      M.mem ξ q.support ∧ M.mem x q.graph.length := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨a,ha,le,xa⟩ := h.graph.past zf (Q.length_limit ok.params) xl
  obtainₛ U, ins := ⟪p.support ∪ {ξ}⟫
  have small := ZF.infinite_insert_l (pairs Z) zf ok.params.omega ok.params.infinite h.small ins
  have sub : M.MemberSubset U α := fun i hi =>
    ((ins i).mp hi).elim (h.sub i) (fun eq => eq.symm ▸ ia)
  obtain ⟨q,hq,ext,eq,same⟩ := h.enlarge ok ha le
    (fun i hi => (ins i).mpr (.inl hi)) sub small
  exact ⟨q,hq,ext,same.symm ▸ (ins ξ).mpr (.inr rfl),eq.symm ▸ xa⟩

/-- On the lower part the decisions come from s. On the upper part they
come from p. The cut of the resulting condition is exactly s. -/
theorem lift (ba : M.MemberSubset β α) (cut : p.Cut (pairs Z) β r)
    (hs : Valid (pairs Z) d H β s) (sr : s.Extends (pairs Z) r) :
    ∃ q : State M, Valid (pairs Z) d H α q ∧ q.Extends (pairs Z) p ∧
      q.Cut (pairs Z) β s := by
  have graph : s.graph.Extends (pairs Z) p.graph := cut.1.symm ▸ sr.1
  have keep : PreservesBelow (pairs Z) p.graph.length β p.table s.table := by
    intro i ib f hf
    obtain ⟨g,ig,rest⟩ := sr.2 i f ((cut.2.2 i f).mpr ⟨ib,hf⟩)
    exact ⟨g,ig,cut.1.symm ▸ rest⟩
  obtain ⟨U,W,both,small,fam,rest,all,above⟩ := lift_tables ok.params h.graph hs.graph graph
    h.family hs.family hs.sub keep h.small hs.small
  let q : State M := ⟨s.graph,U,W⟩
  have ext : q.Extends (pairs Z) p := ⟨graph,all⟩
  have low : q.Cut (pairs Z) β s := ⟨rfl,rest⟩
  have qs : q.Extends (pairs Z) s := by
    refine ⟨Q.State.Extends.refl _ _,fun i f hf => ?_⟩
    exact ⟨f,((rest.2 i f).mp hf).2,self_rest (hs.family.2.2 i f hf).1⟩
  have ua : M.MemberSubset U α := fun i hi =>
    ((both i).mp hi).elim (h.sub i) (fun is' => ba i (hs.sub i is'))
  refine ⟨q,⟨hs.graph,ua,small,fam,?_⟩,ext,low⟩
  intro i g ig x y edge eq B R τ stage name v vb vn cone
  by_cases ib : M.mem i β
  · exact hs.transfer qs edge ⟨g,(rest.2 i g).mpr ⟨ib,ig⟩,eq⟩ stage name vb vn cone
  · exact h.transfer ext edge (above i g ib ig x y edge eq) stage name vb vn cone

end State.Valid
end Erdos739.Direct
