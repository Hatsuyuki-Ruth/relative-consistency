module

public import Erdos739.LabelClub

@[expose] public section

/-! # Permanent and temporary labellings

A labelling is a partial injection from the column indices into θ with
nonstationary range. Extensions preserve all old assignments, and all
new labels must exceed the given slot. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g h i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}

set_predicate Avoids / avoids_m (π C) in M :=
  ⟪∀ x y, entry_sat_l(x,y,π) → ¬ y ∈ C⟫

set_predicate AddsAbove / addsAbove_m (π σ m) in M :=
  ⟪(∀ x y, entry_sat_l(x,y,π) → entry_sat_l(x,y,σ)) ∧
    ∀ x y, entry_sat_l(x,y,σ) → entry_sat_l(x,y,π) ∨ m ∈ y⟫

section
variable (I : 𝒞.Interpretation M)
set_predicate Labelling / labelling_m[𝒞] (α θ π) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(π) ∧
    (∀ x y, entry_sat_l(x,y,π) → x ∈ α ∧ y ∈ θ) ∧
    (∀ x v y, entry_sat_l(x,y,π) → entry_sat_l(v,y,π) →
      Formula.satisfies_extensionalEq_iff_eq(x,v)) ∧
    ∃ C, Oc_club_d(θ,C) ∧ Avoids(π,C)⟫
end

theorem AddsAbove.refl (π m : M.Domain) : AddsAbove π π m :=
  ⟨fun _ _ => id,fun _ _ h => .inl h⟩

theorem AddsAbove.trans (a : AddsAbove π σ m) (b : AddsAbove σ τ m) : AddsAbove π τ m :=
  ⟨fun x y e => b.1 x y (a.1 x y e),fun x y e => (b.2 x y e).elim (a.2 x y) Or.inr⟩

theorem AddsAbove.lower (a : AddsAbove π σ n) (reg : Labelling (pairs Z) α θ σ)
    (ord : M.IsOrdinal θ) (mn : M.mem m n) : AddsAbove π σ m :=
  ⟨a.1,fun x y e => (a.2 x y e).imp_right fun ny =>
    (ord.mem (reg.2.1 x y e).2).transitive n ny m mn⟩

theorem Labelling.domain (label : Labelling (pairs Z) α θ π) :
    ∃ S, M.IsDomainOf (pairs Z) S π ∧ M.MemberSubset S α ∧
      M.IsSetInjectionFromTo (pairs Z) π S θ := by
  have zf := ZFC.models_zf_l Z
  obtainₛ S, read := ⟪x ∈ α | ∃ y, entry_sat_l(x,y,π)⟫
  have dom : M.IsDomainOf (pairs Z) S π := by
    intro x
    refine (read x).trans ⟨And.right,?_⟩
    rintro ⟨y,e⟩
    exact ⟨(label.2.1 x y e).1,y,e⟩
  refine ⟨S,dom,fun x h => ((read x).mp h).1,⟨label.1,dom,?_⟩,label.2.2.1⟩
  intro x xs
  obtain ⟨y,e⟩ := (dom x).mp xs
  exact ⟨y,(label.2.1 x y e).2,e⟩

/-- Add precisely the missing indices of K. The assigned labels are
isolated points in the old unused club. -/
theorem Labelling.extend (label : Labelling (pairs Z) α θ π)
    (params : Prep.Parameters (pairs Z) ω θ L E) (mt : M.mem m θ)
    (sub : M.MemberSubset K α) (small : M.CardinalLessOrEqual (pairs Z) K θ) :
    ∃ σ, Labelling (pairs Z) α θ σ ∧ AddsAbove π σ m ∧
      ∀ x, (∃ y, Entry_d M x y σ) ↔ (∃ y, Entry_d M x y π) ∨ M.mem x K := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨C,club,avoid⟩ := label.2.2.2
  obtain ⟨D,closed,dc,acc⟩ := accumulation_club params club
  obtain ⟨U,size,free⟩ := isolated_labels params club mt
  obtain ⟨g,inj⟩ := Prep.compose_bound zf small size
  have good x y (e : Entry_d M x y g) := free y (inj.1.output_mem_of_pairMember e)
  obtainₛ V, both := ⟪α ∪ θ⟫
  obtainₛ σ, rel, read := ⟪x, y ∈ V | entry_sat_l(x,y,π) ∨
    ((¬ ∃ v, entry_sat_l(x,v,π)) ∧ entry_sat_l(x,y,g))⟫ using (pairs Z)
  have bounds x y (h : Entry_d M x y π ∨ ((¬ ∃ v, Entry_d M x v π) ∧ Entry_d M x y g)) :
      M.mem x α ∧ M.mem y θ :=
    h.elim (label.2.1 x y) (fun e => ⟨sub x (inj.1.input_mem_of_pairMember e.2),
      club.1.1 _ (good x y e.2).1⟩)
  have spec x y : Entry_d M x y σ ↔ Entry_d M x y π ∨
      ((¬ ∃ v, Entry_d M x v π) ∧ Entry_d M x y g) :=
    (read x y).trans ⟨fun h => h.2.2,fun h => ⟨(both x).mpr (.inl (bounds x y h).1),
      (both y).mpr (.inr (bounds x y h).2),h⟩⟩
  have keep x y (e : Entry_d M x y π) := (spec x y).mpr (.inl e)
  refine ⟨σ,⟨⟨rel.1,?_⟩,fun x y e => bounds x y ((spec x y).mp e),?_,D,closed,?_⟩,
    ⟨keep,fun x y e => ((spec x y).mp e).imp_right fun h => (good x y h.2).2.1⟩,?_⟩
  · intro x y v xy xv
    rcases (spec x y).mp xy with a | a <;> rcases (spec x v).mp xv with b | b
    · exact label.1.2 x y v a b
    · exact (b.1 ⟨y,a⟩).elim
    · exact (a.1 ⟨v,b⟩).elim
    · exact inj.1.1.2 x y v a.2 b.2
  · intro x v y xy vy
    rcases (spec x y).mp xy with a | a <;> rcases (spec v y).mp vy with b | b
    · exact label.2.2.1 x v y a b
    · exact (avoid x y a (good v y b.2).1).elim
    · exact (avoid v y b (good x y a.2).1).elim
    · exact inj.2 x v y a.2 b.2
  · intro x y xy yd
    exact ((spec x y).mp xy).elim (fun e => avoid x y e (dc y yd))
      (fun e => (good x y e.2).2.2 (acc y yd))
  · intro x
    constructor
    · rintro ⟨y,e⟩
      exact ((spec x y).mp e).elim (fun a => .inl ⟨y,a⟩)
        (fun b => .inr (inj.1.input_mem_of_pairMember b.2))
    · intro h
      by_cases old : ∃ y, Entry_d M x y π
      · exact old.imp (keep x)
      obtain ⟨y,_,e⟩ := inj.1.2.2 x (h.resolve_left old)
      exact ⟨y,(spec x y).mpr (.inr ⟨old,e⟩)⟩

end Erdos739.Direct.Classification
