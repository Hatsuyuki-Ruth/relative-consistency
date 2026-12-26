module

public import Erdos739.DirectGraph

@[expose] public section

/-! # Density and the generic columns of a direct stage -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {F S C π : M.Domain}

def ColumnTable (M : Structure.{u}) (B z ξ F : M.Domain) : Prop :=
  ∀ u, M.mem u B → u ≠ z → ∀ p : State M, p.Code u →
    ∀ f, Entry_d M u f F ↔ Entry_d M ξ f p.table

theorem ColumnTable.occurs (tab : ColumnTable M B z ξ F) (ub : M.mem u B) (un : u ≠ z)
    (pu : p.Code u) : Occurs F u x c ↔ ∃ f, Entry_d M ξ f p.table ∧ Entry_d M x c f :=
  exists_congr fun f => and_congr (tab u ub un p pu f) Iff.rfl

namespace Stage
variable (O : Stage (pairs Z) d H α B R) (ok : d.Valid Z)
include O ok

/-- The ξ-th column reading table is a ground set of pairs (condition,
function). Conditions with ξ outside their support contribute no entry. -/
theorem column_table (ξ : M.Domain) : ∃ F, ColumnTable M B d.z ξ F := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨S,sq⟩ := ZF.exists_cartesianProduct zf I d.L d.ω
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet zf S
  obtainₛ U, both := ⟪B ∪ Y⟫
  obtainₛ F, _rel, read := ⟪u, f ∈ U | u ∈ B ∧ u ≠ d.z ∧
    ∃ a K T, Prep.Triple(u,a,K,T) ∧ entry_sat_l(ξ,f,T)⟫ using I
  refine ⟨F,fun u ub un p pu f => ?_⟩
  obtain ⟨q,qu,h⟩ := O.unpack ub un
  have eq := pu.unique qu
  subst q
  obtain ⟨v,code,_⟩ := pu
  constructor
  · intro uf
    obtain ⟨_,_,_,_,a,K,T,tri,hf⟩ := (read u f).mp uf
    exact (code.unique tri).2.2.symm ▸ hf
  · intro hf
    have fn := (h.family.2.2 ξ f hf).1
    have fy : M.mem f Y := by
      apply (pow f).mpr
      intro t tf
      obtain ⟨x,c,pair⟩ := fn.1.1 t tf
      have xc : M.PairMember I x c f := ⟨t,pair,tf⟩
      exact (sq t).mpr ⟨x,ok.params.lambda.1.transitive _ h.graph.1 x
        (fn.input_mem_of_pairMember xc),c,fn.output_mem_of_pairMember xc,pair⟩
    exact (read u f).mpr ⟨(both u).mpr (.inl ub),(both f).mpr (.inr fy),ub,un,_,_,_,code,hf⟩

theorem column_order (ia : M.mem ξ α) (tab : ColumnTable M B d.z ξ F) :
    ColumnOrder M B R d.z d.L d.ω F := by
  constructor
  · intro u ub un v vu x c e
    obtain ⟨p,pu,_⟩ := O.unpack ub un
    obtain ⟨q,qv,_⟩ := O.unpack vu.1 vu.2.1
    obtain ⟨f,hf,xc⟩ := (tab.occurs ub un pu).mp e
    obtain ⟨g,hg,rest⟩ := (O.le ok qv pu vu.2.2).2 ξ f hf
    exact (tab.occurs vu.1 vu.2.1 qv).mpr ⟨g,hg,((rest.2 x c).mp xc).2⟩
  · intro u ub un x c e
    obtain ⟨p,pu,h⟩ := O.unpack ub un
    obtain ⟨f,hf,xc⟩ := (tab.occurs ub un pu).mp e
    have fn := (h.family.2.2 ξ f hf).1
    exact ⟨ok.params.lambda.1.transitive _ h.graph.1 x (fn.input_mem_of_pairMember xc),
      fn.output_mem_of_pairMember xc⟩
  · intro u ub un x c k xc xk
    obtain ⟨p,pu,h⟩ := O.unpack ub un
    obtain ⟨f,hf,fc⟩ := (tab.occurs ub un pu).mp xc
    obtain ⟨g,hg,gk⟩ := (tab.occurs ub un pu).mp xk
    have eq := h.family.1.2 ξ f g hf hg
    subst g
    exact (h.family.2.2 ξ f hf).1.1.2 x c k fc gk
  · intro x xl u ub un
    obtain ⟨p,pu,h⟩ := O.unpack ub un
    obtain ⟨q,hq,le,iq,xq⟩ := h.include_column ok ia xl
    obtain ⟨v,qv⟩ := q.code_exists (ZFC.models_zf_l Z)
    have vu := O.below ok qv hq pu h le
    obtain ⟨g,hg⟩ := (hq.family.2.1 ξ).mp iq
    obtain ⟨c,_,xc⟩ := (hq.family.2.2 ξ g hg).1.2.2 x xq
    exact ⟨v,vu,c,(tab.occurs vu.1 vu.2.1 qv).mpr ⟨g,hg,xc⟩⟩

theorem length_dense (xl : M.mem x d.L) (ub : M.mem u B) (un : u ≠ d.z) :
    ∃ v, Below_d M B R d.z v u ∧ ∃ q : State M, q.Code v ∧ M.mem x q.graph.length := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨p,pu,h⟩ := O.unpack ub un
  obtain ⟨a,ha,le,xa⟩ := h.graph.past zf (Q.length_limit ok.params) xl
  obtain ⟨q,hq,ext,eq⟩ := h.change_graph ok ha le
  obtain ⟨v,qv⟩ := q.code_exists zf
  exact ⟨v,O.below ok qv hq pu h ext,q,qv,eq.symm ▸ xa⟩

/-- The hypothesis of (4) can be read directly from T and F at the
larger stage. Its conclusion is density at the smaller stage. -/
theorem agreement (P : Stage (pairs Z) d H ξ C S) (map : CutMap (pairs Z) B C d.z ξ π)
    (slot : AtStage H ξ C S) (name : Entry_d M ξ τ d.N)
    (graph : GraphTables M B d.z T W) (tab : ColumnTable M B d.z ξ F)
    (ua : Entry_d M u a π) (edge : Occurs T u x y)
    (same : ∃ c, Occurs F u x c ∧ Occurs F u y c) :
    Dense_d M C S d.z (AgreesAt C S d.z d.b τ x y) a := by
  obtain ⟨ub,un,_⟩ := (map u a).mp ua
  obtain ⟨p,pu,h⟩ := O.unpack ub un
  obtain ⟨k,xk,yk⟩ := same
  obtain ⟨f,hf,fx⟩ := (tab.occurs ub un pu).mp xk
  obtain ⟨g,hg,gy⟩ := (tab.occurs ub un pu).mp yk
  have eq := h.family.1.2 ξ f g hf hg
  subst g
  exact O.equation_four P ok map slot name ua pu hf ((graph u ub un p pu).1 x y |>.mp edge)
    ⟨k,fx,gy⟩

end Stage
end Erdos739.Direct
