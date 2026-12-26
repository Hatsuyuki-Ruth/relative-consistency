module

public import Erdos739.LemmaFour

@[expose] public section

/-! # Chains of conditions in the proof of Lemma 5

The index set and sequence are internal to the ground model. A chain
reserves the supremum of the preceding lengths before the next arbitrary
strengthening. In particular a later record cannot occupy that position. -/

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

set_predicate Frame / frame_m (F i ρ A P D K T) in M :=
  ⟪∃ v, entry_sat_l(i,v,F) ∧ Pack(v,ρ,A,P,D,K,T)⟫

set_predicate Reached / reached_m (F i y) in M :=
  ⟪∃ ρ A P D K T, Frame(F,i,ρ,A,P,D,K,T) ∧ y ∈ ρ⟫

set_predicate CutPoint / cutPoint_m (F β δ) in M :=
  ⟪∀ y, y ∈ δ ↔ ∃ i ∈ β, Reached(F,i,y)⟫

set_predicate Reserved / reserved_m (x δ) in M :=
  ⟪∀ ρ A P D K T, Pack(x,ρ,A,P,D,K,T) →
    δ ∈ ρ ∧ ∀ a, ¬ entry_sat_l(a,δ,A) ∧ ¬ entry_sat_l(a,δ,D)⟫

def At (F i : M.Domain) (p : State M) : Prop :=
  Frame F i p.graph.length p.graph.graph p.graph.labels p.graph.records p.support p.table

def Along (F : M.Domain) (p : State M) : Prop := ∃ i, At F i p

def Blank (p : State M) (δ : M.Domain) : Prop :=
  M.mem δ p.graph.length ∧ ∀ a, ¬ Entry_d M a δ p.graph.graph ∧ ¬ Entry_d M a δ p.graph.records

theorem reserved_iff (px : p.Code x) : Reserved x δ ↔ Blank p δ := by
  refine ⟨fun h => h _ _ _ _ _ _ px,?_⟩
  intro h ρ A P D K T code
  have eq := px.unique (q := ⟨⟨ρ,A,P,D⟩,K,T⟩) code
  subst p
  exact h

theorem Blank.keep (blank : Blank p δ) (le : q.Extends (pairs Z) p) : Blank q δ := by
  obtain ⟨mem,h⟩ := blank
  obtain ⟨a,_,b⟩ := le.1.2 δ mem
  exact ⟨le.1.1 δ mem,fun x => ⟨fun e => (h x).1 ((a x).mp e),
    fun e => (h x).2 ((b x).mp e)⟩⟩

structure Chain (Z : M.Models ZFC) (d : Setup M) (H α F β : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) F β
  small : M.CardinalLessOrEqual (pairs Z) β d.θ
  total : ∀ i, M.mem i β → ∃ p, At F i p
  valid : ∀ {p}, Along F p → p.Valid (pairs Z) d H α
  mono : ∀ {i j p q}, M.mem i j → At F i p → At F j q → q.Extends (pairs Z) p
  reserve : ∀ {i p δ}, At F i p → CutPoint F i δ → Blank p δ

theorem reached_iff : Reached F i y ↔ ∃ p, At F i p ∧ M.mem y p.graph.length := by
  exact ⟨fun ⟨ρ,A,P,D,K,T,h,hy⟩ => ⟨⟨⟨ρ,A,P,D⟩,K,T⟩,h,hy⟩,
    fun ⟨_,h,hy⟩ => ⟨_,_,_,_,_,_,h,hy⟩⟩

namespace Chain
variable (h : Chain Z d H α F β)
include h

theorem index (ip : At F i p) : M.mem i β :=
  (h.seq.2.2 i).mpr (by obtain ⟨v,iv,_⟩ := ip; exact ⟨v,iv⟩)

theorem unique (ip : At F i p) (iq : At F i q) : p = q := by
  obtain ⟨x,ix,px⟩ := ip
  obtain ⟨y,iy,qy⟩ := iq
  have eq := h.seq.2.1.2 i x y ix iy
  subst y
  exact State.Code.unique px qy

theorem directed (cp : Along F p) (cq : Along F q) :
    ∃ r, Along F r ∧ r.Extends (pairs Z) p ∧ r.Extends (pairs Z) q := by
  obtain ⟨i,ip⟩ := cp
  obtain ⟨j,jq⟩ := cq
  have rp := (h.valid ⟨i,ip⟩).refl
  have rq := (h.valid ⟨j,jq⟩).refl
  rcases h.seq.1.compare_eq_l Z.1 (h.index ip) (h.index jq) with e | ij | ji
  · subst j
    have eq := h.unique ip jq
    subst q
    exact ⟨p,⟨i,ip⟩,rp,rp⟩
  · exact ⟨q,⟨j,jq⟩,h.mono ij ip jq,rq⟩
  · exact ⟨p,⟨i,ip⟩,rp,h.mono ji jq ip⟩

theorem reached (ip : At F i p) : Reached F i y ↔ M.mem y p.graph.length := by
  rw [reached_iff]
  exact ⟨fun ⟨_,iq,yq⟩ => h.unique iq ip ▸ yq,fun yp => ⟨p,ip,yp⟩⟩

theorem cut_iff (cut : CutPoint F β δ) (y : M.Domain) :
    M.mem y δ ↔ ∃ p, Along F p ∧ M.mem y p.graph.length := by
  refine (cut y).trans ⟨?_,?_⟩
  · rintro ⟨i,_,reach⟩
    obtain ⟨p,ip,yp⟩ := reached_iff.mp reach
    exact ⟨p,⟨i,ip⟩,yp⟩
  · rintro ⟨p,⟨i,ip⟩,yp⟩
    exact ⟨i,h.index ip,(h.reached ip).mpr yp⟩

theorem subset (cut : CutPoint F β δ) (cp : Along F p) : M.MemberSubset p.graph.length δ :=
  fun y hy => (h.cut_iff cut y).mpr ⟨p,cp,hy⟩

end Chain

end Erdos739.Direct.Fusion
