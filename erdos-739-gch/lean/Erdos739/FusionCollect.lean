module

public import Erdos739.FusionChain

@[expose] public section

/-! # Internal unions of the fields along a chain

Replacement gives the set of entries of each field. The union support and
the supremum of the lengths have size at most θ, so the supremum is below λ. -/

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

def Collected (F : M.Domain) (field : State M → M.Domain) (U : M.Domain) : Prop :=
  ∀ x, M.mem x U ↔ ∃ p, Along F p ∧ M.mem x (field p)

variable {field : State M → M.Domain}

theorem Collected.entry (un : Collected F field U) :
    Entry_d M x y U ↔ ∃ p, Along F p ∧ Entry_d M x y (field p) := by
  constructor
  · rintro ⟨v,pair,hv⟩
    obtain ⟨p,cp,hp⟩ := (un v).mp hv
    exact ⟨p,cp,v,pair,hp⟩
  · rintro ⟨p,cp,v,pair,hp⟩
    exact ⟨v,pair,(un v).mpr ⟨p,cp,hp⟩⟩

theorem Collected.rel (un : Collected F field U)
    (good : ∀ p, Along F p → M.IsSetRelation I (field p)) : M.IsSetRelation I U := by
  intro v hv
  obtain ⟨p,cp,hp⟩ := (un v).mp hv
  exact good p cp v hp

private def Field (F : M.Domain) (field : State M → M.Domain) (i y : M.Domain) : Prop :=
  ∃ ρ A P D K T, Frame F i ρ A P D K T ∧ field ⟨⟨ρ,A,P,D⟩,K,T⟩ = y

namespace Chain
variable (h : Chain Z d H α F β) (ok : d.Valid Z)
include h

private theorem field_total (field : State M → M.Domain) :
    ∀ i, M.mem i β → ∃ y, Field F field i y := by
  intro i hi
  obtain ⟨s,ip⟩ := h.total i hi
  exact ⟨field s,_,_,_,_,_,_,ip,rfl⟩

private theorem field_unique (field : State M → M.Domain) :
    ∀ i, M.mem i β → ∀ y w, Field F field i y → Field F field i w → y = w := by
  rintro i _ _ _ ⟨ρ,A,P,D,K,T,v,rfl⟩ ⟨σ,E,Q,X,J,W,w,rfl⟩
  exact congrArg field (h.unique (i := i) (p := ⟨⟨ρ,A,P,D⟩,K,T⟩) (q := ⟨⟨σ,E,Q,X⟩,J,W⟩) v w)

include ok

private theorem collect (field : State M → M.Domain)
    (image : ∀ y, M.mem y Y ↔ ∃ i, M.mem i β ∧ Field F field i y)
    (fn : M.IsSetFunctionFromTo (pairs Z) g β Y)
    (graph : ∀ i y, Entry_d M i y g ↔ M.mem i β ∧ Field F field i y) :
    ∃ U, Collected F field U ∧
      ((∀ p, Along F p → M.CardinalLessOrEqual (pairs Z) (field p) d.θ) →
        M.CardinalLessOrEqual (pairs Z) U d.θ) := by
  have zf := ZFC.models_zf_l Z
  have spec : ∀ y, M.mem y Y ↔ ∃ p, Along F p ∧ field p = y := by
    intro y
    rw [image y]
    constructor
    · rintro ⟨i,_,ρ,A,P,D,K,T,v,e⟩
      exact ⟨⟨⟨ρ,A,P,D⟩,K,T⟩,⟨i,v⟩,e⟩
    · rintro ⟨s,⟨i,v⟩,rfl⟩
      exact ⟨i,h.index v,_,_,_,_,_,_,v,rfl⟩
  have small := ZFC.surjection_bound_l (pairs Z) Z fn (by
    intro y hy
    obtain ⟨i,hi,hf⟩ := (image y).mp hy
    exact ⟨i,hi,(graph i y).mpr ⟨hi,hf⟩⟩)
  obtainₛ U, union := ⟪⋃ Y⟫
  refine ⟨U,fun x => ?_,?_⟩
  · rw [union x]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨p,cp,rfl⟩ := (spec y).mp hy
      exact ⟨p,cp,hxy⟩
    · rintro ⟨p,cp,hx⟩
      exact ⟨_,(spec _).mpr ⟨p,cp,rfl⟩,hx⟩
  · intro count
    apply ZFC.infinite_union_l (pairs Z) Z ok.params.omega ok.params.infinite
      (Prep.compose_bound zf small h.small) union
    intro y hy
    obtain ⟨p,cp,rfl⟩ := (spec y).mp hy
    exact count p cp

theorem lengths : ∃ U, Collected F (fun p : State M => p.graph.length) U ∧
    ((∀ p, Along F p → M.CardinalLessOrEqual (pairs Z) p.graph.length d.θ) →
      M.CardinalLessOrEqual (pairs Z) U d.θ) := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y, im, g, fn, read :=
    ⟪i ∈ β ↦ y | ∃ ρ A P D K T, Frame(F,i,ρ,A,P,D,K,T) ∧ ρ = y⟫ using (pairs Z)
  case total => exact h.field_total (fun p : State M => p.graph.length)
  case unique => exact h.field_unique (fun p : State M => p.graph.length)
  exact h.collect ok (fun p : State M => p.graph.length) im fn read

theorem supports : ∃ U, Collected F State.support U ∧
    ((∀ p, Along F p → M.CardinalLessOrEqual (pairs Z) p.support d.θ) →
      M.CardinalLessOrEqual (pairs Z) U d.θ) := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y, im, g, fn, read :=
    ⟪i ∈ β ↦ y | ∃ ρ A P D K T, Frame(F,i,ρ,A,P,D,K,T) ∧ K = y⟫ using (pairs Z)
  case total => exact h.field_total State.support
  case unique => exact h.field_unique State.support
  exact h.collect ok State.support im fn read

theorem edges : ∃ U, Collected F (fun p : State M => p.graph.graph) U ∧
    ((∀ p, Along F p → M.CardinalLessOrEqual (pairs Z) p.graph.graph d.θ) →
      M.CardinalLessOrEqual (pairs Z) U d.θ) := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y, im, g, fn, read :=
    ⟪i ∈ β ↦ y | ∃ ρ A P D K T, Frame(F,i,ρ,A,P,D,K,T) ∧ A = y⟫ using (pairs Z)
  case total => exact h.field_total (fun p : State M => p.graph.graph)
  case unique => exact h.field_unique (fun p : State M => p.graph.graph)
  exact h.collect ok (fun p : State M => p.graph.graph) im fn read

theorem labels : ∃ U, Collected F (fun p : State M => p.graph.labels) U ∧
    ((∀ p, Along F p → M.CardinalLessOrEqual (pairs Z) p.graph.labels d.θ) →
      M.CardinalLessOrEqual (pairs Z) U d.θ) := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y, im, g, fn, read :=
    ⟪i ∈ β ↦ y | ∃ ρ A P D K T, Frame(F,i,ρ,A,P,D,K,T) ∧ P = y⟫ using (pairs Z)
  case total => exact h.field_total (fun p : State M => p.graph.labels)
  case unique => exact h.field_unique (fun p : State M => p.graph.labels)
  exact h.collect ok (fun p : State M => p.graph.labels) im fn read

theorem records : ∃ U, Collected F (fun p : State M => p.graph.records) U ∧
    ((∀ p, Along F p → M.CardinalLessOrEqual (pairs Z) p.graph.records d.θ) →
      M.CardinalLessOrEqual (pairs Z) U d.θ) := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y, im, g, fn, read :=
    ⟪i ∈ β ↦ y | ∃ ρ A P D K T, Frame(F,i,ρ,A,P,D,K,T) ∧ D = y⟫ using (pairs Z)
  case total => exact h.field_total (fun p : State M => p.graph.records)
  case unique => exact h.field_unique (fun p : State M => p.graph.records)
  exact h.collect ok (fun p : State M => p.graph.records) im fn read

theorem supremum : ∃ δ, M.mem δ d.L ∧ CutPoint F β δ := by
  have o := ok.params.lambda.1
  obtain ⟨δ,un,small⟩ := h.lengths ok
  have od : M.IsOrdinal δ := by
    apply KP.ordinal_of_transitive_l (ZF.modelsKP (ZFC.models_zf_l Z))
    · intro a ha b ba
      obtain ⟨p,cp,ap⟩ := (un a).mp ha
      exact (un b).mpr ⟨p,cp,(o.mem (h.valid cp).graph.1).transitive a ap b ba⟩
    · intro a ha
      obtain ⟨p,cp,ap⟩ := (un a).mp ha
      exact (o.mem (h.valid cp).graph.1).mem ap
  refine ⟨δ,(ok.params.lambda.2 δ od).mpr (small ?_),fun y => (un y).trans ?_⟩
  · intro p cp
    have pl := (h.valid cp).graph.1
    exact (ok.params.lambda.2 _ (o.mem pl)).mp pl
  · constructor
    · rintro ⟨p,⟨i,ip⟩,yp⟩
      exact ⟨i,h.index ip,(h.reached ip).mpr yp⟩
    · rintro ⟨i,_,reach⟩
      obtain ⟨p,ip,yp⟩ := reached_iff.mp reach
      exact ⟨p,⟨i,ip⟩,yp⟩

end Chain

end Erdos739.Direct.Fusion
