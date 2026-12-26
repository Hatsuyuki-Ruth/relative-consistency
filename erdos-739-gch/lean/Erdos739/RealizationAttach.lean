module

public import Erdos739.RealizationRule

@[expose] public section

/-! # Attaching one new column above a fixed prefix -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M}
  {p : State M}
  {α ξ H W : M.Domain}

/-- The earlier table is retained exactly. A condition in Pξ can have
extra columns, but all of them lie strictly below the new stage. -/
theorem attach (ok : setup.Valid Z) (oa : M.IsOrdinal α) (xa : M.mem ξ α)
    (hp : p.Valid (pairs Z) setup H ξ)
    (fn : M.IsSetFunctionFromTo (pairs Z) W p.graph.length setup.ω)
    (om : Q.OmitsRecords (pairs Z) setup.ω setup.E W p.graph.length p.graph.records)
    (rule : ∀ x y, Entry_d M x y p.graph.graph → SameValue (pairs Z) W x y →
      ∀ C S σ, AtStage H ξ C S → Entry_d M ξ σ setup.N →
        ∀ w, M.mem w C → w ≠ setup.z → p.Cone (pairs Z) ξ w →
          Decide C S setup.z setup.b σ x y w) :
    ∃ q : State M, q.Valid (pairs Z) setup H α ∧ q.Extends (pairs Z) p ∧
      (∀ i, M.mem i q.support → M.mem i ξ ∨ i = ξ) ∧ Entry_d M ξ W q.table := by
  have zf := ZFC.models_zf_l Z
  have irr := KP.mem_irrefl_d (ZF.modelsKP zf) ξ
  obtainₛ U,ins := ⟪p.support ∪ {ξ}⟫
  have small := ZF.infinite_insert_l (pairs Z) zf ok.params.omega ok.params.infinite hp.small ins
  have sub (i) (iu : M.mem i U) : M.mem i ξ ∨ i = ξ :=
    ((ins i).mp iu).imp_left (hp.sub i)
  obtainₛ V,_im,T,map,read := ⟪i ∈ U ↦ g | entry_sat_l(i,g,p.table) ∨
    (i = ξ ∧ g = W)⟫ using (pairs Z)
  case total =>
    intro i iu
    rcases (ins i).mp iu with ip | rfl
    · obtain ⟨g,ig⟩ := (hp.family.2.1 i).mp ip
      exact ⟨g,.inl ig⟩
    · exact ⟨W,.inr ⟨rfl,rfl⟩⟩
  case unique =>
    rintro i _ f g (a | ⟨ai,af⟩) (b | ⟨bi,bg⟩)
    · exact hp.family.1.2 i f g a b
    · exact (irr (bi ▸ hp.idx a)).elim
    · exact (irr (ai ▸ hp.idx b)).elim
    · exact af.trans bg.symm
  let q := State.mk p.graph U T
  have ua : M.MemberSubset U α := by
    intro i hi
    rcases sub i hi with ix | rfl
    · exact oa.transitive ξ xa i ix
    · exact xa
  have le : q.Extends (pairs Z) p := by
    refine ⟨Q.State.Extends.refl _ _,fun i g ig => ?_⟩
    have iu := (ins i).mpr (.inl ((hp.family.2.1 _).mpr ⟨g,ig⟩))
    exact ⟨g,(read i g).mpr ⟨iu,.inl ig⟩,self_rest (hp.family.2.2 i g ig).1⟩
  refine ⟨q,⟨hp.graph,ua,small,⟨map.1,map.2.1,?_⟩,?_⟩,le,sub,
    (read ξ W).mpr ⟨(ins ξ).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩⟩
  · intro i g ig
    rcases ((read i g).mp ig).2 with old | ⟨_,rfl⟩
    · exact hp.family.2.2 i g old
    · exact ⟨fn,om⟩
  · intro i g ig x y edge same C S σ slot xs w wc wn cone
    rcases ((read i g).mp ig).2 with old | ⟨rfl,rfl⟩
    · exact hp.transfer le edge ⟨g,old,same⟩ slot xs wc wn cone
    · have h : q.Cone (pairs Z) i w := cone
      exact rule x y edge same C S σ slot xs w wc wn (h.weaken le.1 (le.2.below i))

end Erdos739.Direct.Ladder
