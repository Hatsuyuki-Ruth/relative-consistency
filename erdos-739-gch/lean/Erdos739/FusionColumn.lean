module

public import Erdos739.FusionGraph

@[expose] public section

/-! # Columns at a common strengthening

An old colour can be read at any stage that has both the index and the
vertex. The supremum vertex receives colour zero in every column. -/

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

set_predicate Cell / cell_m (F ξ x c) in M :=
  ⟪∃ i ρ A P D K T f, Frame(F,i,ρ,A,P,D,K,T) ∧ entry_sat_l(ξ,f,T) ∧ entry_sat_l(x,c,f)⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate Column / column_m[𝒞] (F δ z ξ g) in M using I :=
  ⟪relationSet(g) ∧ ∀ x c, pairIn(x,c,g) ↔ Cell(F,ξ,x,c) ∨
    (Formula.satisfies_extensionalEq_iff_eq(x,δ) ∧ Formula.satisfies_extensionalEq_iff_eq(c,z))⟫

end

theorem cell_iff : Cell F ξ x c ↔
    ∃ p, Along F p ∧ ∃ f, Entry_d M ξ f p.table ∧ Entry_d M x c f := by
  exact ⟨fun ⟨i,ρ,A,P,D,K,T,f,h,e,v⟩ => ⟨⟨⟨ρ,A,P,D⟩,K,T⟩,⟨i,h⟩,f,e,v⟩,
    fun ⟨_,⟨_,h⟩,_,e,v⟩ => ⟨_,_,_,_,_,_,_,_,h,e,v⟩⟩

theorem Column.unique (e : Extensional M) (a : Column I F δ z ξ f)
    (b : Column I F δ z ξ g) : f = g :=
  relation_eq e a.1 b.1 (fun x c => (a.2 x c).trans (b.2 x c).symm)

namespace Chain
variable (h : Chain Z d H α F β) (ok : d.Valid Z)
include h

theorem cell_unique (a : Cell F ξ x c) (b : Cell F ξ x v) : c = v := by
  obtain ⟨p,cp,f,hf,xc⟩ := cell_iff.mp a
  obtain ⟨q,cq,g,hg,xv⟩ := cell_iff.mp b
  obtain ⟨r,cr,rp,rq⟩ := h.directed cp cq
  obtain ⟨u,iu,fu⟩ := rp.2 ξ f hf
  obtain ⟨w,iw,gw⟩ := rq.2 ξ g hg
  have fam := (h.valid cr).family
  have eq := fam.1.2 ξ u w iu iw
  subst w
  exact (fam.2.2 ξ u iu).1.1.2 x c v ((fu.2 x c).mp xc).2 ((gw.2 x v).mp xv).2

variable (cut : CutPoint F β δ)
include cut

theorem cell_bounds (a : Cell F ξ x c) : M.mem x δ ∧ M.mem c d.ω := by
  obtain ⟨p,cp,f,hf,xc⟩ := cell_iff.mp a
  have fn := ((h.valid cp).family.2.2 ξ f hf).1
  exact ⟨h.subset cut cp x (fn.input_mem_of_pairMember xc),fn.output_mem_of_pairMember xc⟩

/-- A single term sees both a specified column and the entire row at x. -/
theorem together (sup : Collected F State.support K) (ik : M.mem ξ K) (xd : M.mem x δ) :
    ∃ p, Along F p ∧ M.mem x p.graph.length ∧ ∃ f, Entry_d M ξ f p.table := by
  obtain ⟨p,cp,ip⟩ := (sup ξ).mp ik
  obtain ⟨q,cq,xq⟩ := (h.cut_iff cut x).mp xd
  obtain ⟨r,cr,rp,rq⟩ := h.directed cp cq
  exact ⟨r,cr,rq.1.1 x xq,((h.valid cr).family.2.1 ξ).mp
    (rp.support (h.valid cp) (h.valid cr) ξ ip)⟩

theorem cell_total (sup : Collected F State.support K) (ik : M.mem ξ K) (xd : M.mem x δ) :
    ∃ c, Cell F ξ x c := by
  obtain ⟨p,cp,xp,f,hf⟩ := h.together cut sup ik xd
  obtain ⟨c,_,xc⟩ := ((h.valid cp).family.2.2 ξ f hf).1.2.2 x xp
  exact ⟨c,cell_iff.mpr ⟨p,cp,f,hf,xc⟩⟩

variable (len : M.SuccessorOf σ δ)
include ok len

theorem column (ξ : M.Domain) : ∃ g, Column (pairs Z) F δ d.z ξ g := by
  have zf := ZFC.models_zf_l Z
  obtainₛ U, both := ⟪σ ∪ d.ω⟫
  obtainₛ g, rel, read := ⟪x, c ∈ U | Cell(F,ξ,x,c) ∨ (x = δ ∧ c = d.z)⟫ using (pairs Z)
  refine ⟨g,rel.1,fun x c => (read x c).trans ⟨fun a => a.2.2,?_⟩⟩
  intro a
  refine ⟨(both x).mpr (.inl ?_),(both c).mpr (.inr ?_),a⟩
  · exact a.elim (fun k => (len x).mpr (.inl (h.cell_bounds cut k).1))
      (fun k => k.1.symm ▸ len.predecessor_mem)
  · exact a.elim (fun k => (h.cell_bounds cut k).2) (fun k => k.2.symm ▸ ok.zero_mem)

end Chain

namespace Column
variable (col : Column (pairs Z) F δ d.z ξ g) (h : Chain Z d H α F β)
  (ok : d.Valid Z) (cut : CutPoint F β δ) (sup : Collected F State.support K) (ik : M.mem ξ K)
include col h cut

theorem functional : M.IsSetFunction (pairs Z) g := by
  refine ⟨col.1,?_⟩
  intro x c v xc xv
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) δ
  have ne {w} (a : Cell F ξ x w) (e : x = δ) : False :=
    irr (e ▸ (h.cell_bounds cut a).1)
  rcases (col.2 x c).mp xc with a | a <;> rcases (col.2 x v).mp xv with b | b
  · exact h.cell_unique a b
  · exact (ne a b.1).elim
  · exact (ne b a.1).elim
  · exact a.2.trans b.2.symm

theorem restriction (cp : Along F p) (hf : Entry_d M ξ f p.table) :
    M.IsRestrictionOf (pairs Z) f g p.graph.length := by
  have fn := ((h.valid cp).family.2.2 ξ f hf).1
  have lift x c (e : Entry_d M x c f) : Entry_d M x c g :=
    (col.2 x c).mpr (.inl (cell_iff.mpr ⟨p,cp,f,hf,e⟩))
  refine ⟨fn.1.1,fun x c => ⟨fun e => ⟨fn.input_mem_of_pairMember e,lift x c e⟩,?_⟩⟩
  rintro ⟨xp,xc⟩
  obtain ⟨v,_,xv⟩ := fn.2.2 x xp
  exact (col.functional h cut).2 x v c (lift x v xv) xc ▸ xv

include ok sup ik

theorem function (len : M.SuccessorOf σ δ) : M.IsSetFunctionFromTo (pairs Z) g σ d.ω := by
  have total x (xs : M.mem x σ) : ∃ c, M.mem c d.ω ∧ Entry_d M x c g := by
    rcases (len x).mp xs with xd | eq
    · obtain ⟨c,a⟩ := h.cell_total cut sup ik xd
      exact ⟨c,(h.cell_bounds cut a).2,(col.2 x c).mpr (.inl a)⟩
    · exact ⟨d.z,ok.zero_mem,(col.2 x d.z).mpr (.inr ⟨Z.1.eq_of_same_members x δ eq,rfl⟩)⟩
  refine ⟨col.functional h cut,fun x => ⟨?_,?_⟩,total⟩
  · intro xs
    obtain ⟨c,_,xc⟩ := total x xs
    exact ⟨c,xc⟩
  · rintro ⟨c,xc⟩
    rcases (col.2 x c).mp xc with a | a
    · exact (len x).mpr (.inl (h.cell_bounds cut a).1)
    · exact a.1.symm ▸ len.predecessor_mem

theorem omits {t : Q.State M} (un : GraphUnion F δ t) :
    Q.OmitsRecords (pairs Z) d.ω d.E g t.length t.records := by
  intro η _ V row
  obtain ⟨a,ea⟩ := row.1
  obtain ⟨p,cp,ep,f,hf⟩ := h.together cut sup ik (un.record_below h cut ea)
  have hp := h.valid cp
  have same := ((un.extends_term h cut cp).2 η ep).2.2
  have old : Q.Row (pairs Z) p.graph.records η V :=
    ⟨⟨a,(same a).mp ea⟩,fun x => (row.2 x).trans (same x)⟩
  have sub := (hp.graph.test (ZFC.models_zf_l Z) (.inr old)).2.1.2.1
  have rest := col.restriction h cut cp hf
  intro n nw
  obtain ⟨c,cw,nc,odd,miss⟩ := (hp.family.2.2 ξ f hf).2 η ep V old n nw
  refine ⟨c,cw,nc,odd,?_⟩
  intro x xv _ xc
  have xp := (ok.params.lambda.1.mem hp.graph.1).transitive η ep x (sub x xv)
  exact miss x xv xp ((rest.2 x c).mpr ⟨xp,xc⟩)

end Column

end Erdos739.Direct.Fusion
