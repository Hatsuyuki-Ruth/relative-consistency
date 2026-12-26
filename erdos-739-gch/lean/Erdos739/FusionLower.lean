module

public import Erdos739.FusionColumn

@[expose] public section

/-! # The common strengthening in Lemma 5

Replacement assembles all merged columns into one table. For equation (4),
choose a term containing the column and the upper endpoint of the edge.
The two colours and the earlier-stage decision are inherited there. -/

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

namespace Chain
variable (h : Chain Z d H α F β) (ok : d.Valid Z)
include h
include ok

theorem table {t : Q.State M} (un : GraphUnion F δ t) (cut : CutPoint F β δ)
    (sup : Collected F State.support K) :
    ∃ T, Family (pairs Z) d.ω d.E t.length t.records K T ∧
      ∀ i g, Entry_d M i g T ↔ M.mem i K ∧ Column (pairs Z) F δ d.z i g := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y, _im, T, fn, read := ⟪i ∈ K ↦ g | Column(F,δ,d.z,i,g)⟫ using (pairs Z)
  case total => exact fun i _ => h.column ok cut un.len i
  case unique => exact fun _ _ _ _ a b => Column.unique Z.1 a b
  refine ⟨T,⟨fn.1,fn.2.1,?_⟩,read⟩
  intro i g ig
  obtain ⟨ik,col⟩ := (read i g).mp ig
  exact ⟨col.function h ok cut sup ik un.len,col.omits h ok cut sup ik un⟩

/-- The same construction works at successor and limit lengths.
The last vertex has no incident edges, no record and colour zero. -/
theorem lower :
    ∃ δ q, CutPoint F β δ ∧ q.Valid (pairs Z) d H α ∧ Blank q δ ∧
      ∀ p, Along F p → q.Extends (pairs Z) p := by
  obtain ⟨δ,dl,cut⟩ := h.supremum ok
  obtain ⟨t,un⟩ := h.graph_union ok δ
  obtain ⟨K,sup,size⟩ := h.supports ok
  obtain ⟨T,fam,read⟩ := h.table ok un cut sup
  let q : State M := ⟨t,K,T⟩
  have le {p} (cp : Along F p) : q.Extends (pairs Z) p := by
    refine ⟨un.extends_term h cut cp,?_⟩
    intro i f hf
    have ik := (sup i).mpr ⟨p,cp,((h.valid cp).family.2.1 i).mpr ⟨f,hf⟩⟩
    obtain ⟨g,ig⟩ := (fam.2.1 i).mp ik
    exact ⟨g,ig,((read i g).mp ig).2.restriction h cut cp hf⟩
  have sub : M.MemberSubset K α := by
    intro i ik
    obtain ⟨p,cp,ip⟩ := (sup i).mp ik
    exact (h.valid cp).sub i ip
  refine ⟨δ,q,cut,⟨un.valid h ok dl cut,sub,size (fun _ cp => (h.valid cp).small),fam,?_⟩,
    un.blank h cut K T,fun _ cp => le cp⟩
  intro i g ig x y edge eq B R τ stage name v vb vn cone
  obtain ⟨ik,col⟩ := (read i g).mp ig
  obtain ⟨p,cp,yp,f,hf⟩ := h.together cut sup ik (un.edge_below h cut edge)
  have hp := h.valid cp
  have old := (((le cp).1.2 y yp).1 x).mp edge
  have xp := (ok.params.lambda.1.mem hp.graph.1).transitive y yp x
    (hp.graph.ladders.1 x y old).2.1
  have rest := col.restriction h cut cp hf
  obtain ⟨c,xc,yc⟩ := eq
  exact hp.transfer (le cp) edge ⟨f,hf,c,(rest.2 x c).mpr ⟨xp,xc⟩,
    (rest.2 y c).mpr ⟨yp,yc⟩⟩ stage name vb vn cone

end Chain

end Erdos739.Direct.Fusion
