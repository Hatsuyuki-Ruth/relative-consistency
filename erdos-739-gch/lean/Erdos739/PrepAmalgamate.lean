module

public import Erdos739.PrepProfiles

@[expose] public section

/-!
# The amalgamation in Lemma 2

The same argument is used for compatibility and for the prescribed first
split. Inclusion of the second set of rows in the first is sufficient.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}

def SameRow (F a P b : M.Domain) : Prop :=
  ∀ j c, Cell F a j c ↔ Cell P b j c

/-- The data after thinning. Agreement on the common support makes the
union single-valued. Repetition of entire rows ensures coherence across
the two sides. -/
structure Aligned (p q : State M) : Prop where
  height : q.height = p.height
  length : q.length = p.length
  guesses : q.guesses = p.guesses
  shared : ∀ a, M.mem a p.support → M.mem a q.support → SameRow p.rows a q.rows a
  represented : ∀ b, M.mem b q.support →
    ∃ a, M.mem a p.support ∧ SameRow p.rows a q.rows b

theorem cell_union {F P U a j c : M.Domain} (h : M.IsUnionOfTwo U F P) :
    Cell U a j c ↔ Cell F a j c ∨ Cell P a j c := by
  constructor
  · rintro ⟨t,ht,code⟩
    exact ((h t).mp ht).imp (fun k => ⟨t,k,code⟩) (fun k => ⟨t,k,code⟩)
  · rintro (⟨t,ht,code⟩ | ⟨t,ht,code⟩)
    · exact ⟨t, (h t).mpr (.inl ht), code⟩
    · exact ⟨t, (h t).mpr (.inr ht), code⟩

theorem Aligned.amalgamate (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hp : p.Valid I ω θ L E) (hq : q.Valid I ω θ L E) (h : Aligned p q) :
    ∃ s, State.Valid I ω θ L E s ∧ s.Extends p ∧ s.Extends q ∧ s.height = p.height ∧
      M.IsUnionOfTwo s.support p.support q.support ∧ M.IsUnionOfTwo s.rows p.rows q.rows := by
  let A := p.support
  let X := q.support
  let F := p.rows
  let P := q.rows
  obtainₛ S, hs := ⟪A ∪ X⟫
  obtainₛ U, hu := ⟪F ∪ P⟫
  have left a (ha : M.mem a A) : SameRow U a F a := by
    intro j c
    rw [cell_union hu]
    exact ⟨fun k => k.elim id fun ac =>
      (h.shared a ha (hq.rect.bounds ac).1 j c).mpr ac, Or.inl⟩
  have right a (ha : M.mem a X) : SameRow U a P a := by
    intro j c
    rw [cell_union hu]
    exact ⟨fun k => k.elim (fun ac =>
      (h.shared a (hp.rect.bounds ac).1 ha j c).mp ac) id, Or.inr⟩
  have rect : Rectangle p.height S U E := by
    apply hp.rect.copy
    · intro t ht
      rcases (hu t).mp ht with tp | tq
      · obtain ⟨a,ha,j,hj,c,hc,code⟩ := hp.rect.1 t tp
        exact ⟨a, (hs a).mpr (.inl ha), j, hj, c, hc, code⟩
      · obtain ⟨a,ha,j,hj,c,hc,code⟩ := hq.rect.1 t tq
        exact ⟨a, (hs a).mpr (.inr ha), j, h.height ▸ hj, c, hc, code⟩
    · intro b hb
      rcases (hs b).mp hb with bp | bq
      · exact ⟨b,bp,left b bp⟩
      obtain ⟨a,ap,eq⟩ := h.represented b bq
      exact ⟨a,ap,fun j c => (right b bq j c).trans (eq j c).symm⟩
  have sub : M.MemberSubset S L :=
    fun a ha => ((hs a).mp ha).elim (hp.2.1 a) (hq.2.1 a)
  have small := ZF.countable_union_two_l I Z params.omega hp.2.2.1 hq.2.2.1 hs
  let s := { p with support := S, rows := U }
  refine ⟨s, ⟨hp.1, sub, small, rect, hp.2.2.2.2⟩, ?_, ?_, rfl, hs, hu⟩
  · exact ⟨fun _ => id, fun a ha => (hs a).mpr (.inl ha), fun t ht => (hu t).mpr (.inl ht),
      fun _ => id, fun _ => id, fun _ _ _ _ _ hj hn => (hn hj).elim⟩
  · exact ⟨fun _ hj => h.height ▸ hj, fun a ha => (hs a).mpr (.inr ha),
      fun t ht => (hu t).mpr (.inr ht), fun _ hi => h.length ▸ hi, fun _ ht => h.guesses ▸ ht,
      fun _ _ _ _ _ hj hn => (hn (h.height.symm ▸ hj)).elim⟩

/-- A common positive extension in the coded order. -/
theorem ProductOrder.compatible (O : ProductOrder I ω θ L E B R z)
    (Z : M.Models ZF) (params : Parameters I ω θ L E) {x y}
    (px : p.Code x) (hp : p.Valid I ω θ L E)
    (qy : q.Code y) (hq : q.Valid I ω θ L E) (h : Aligned p q) :
    ∃ t, Below_d M B R z t x ∧ Below_d M B R z t y := by
  obtain ⟨s,hs,sp,sq,_⟩ := h.amalgamate Z params hp hq
  obtain ⟨t,st⟩ := s.code_exists Z
  exact ⟨t, O.below st hs px hp sp, O.below st hs qy hq sq⟩

/-- No new coordinates are used to merge the two distinguished rows. -/
theorem Aligned.merge_rows (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hp : p.Valid I ω θ L E) (hq : q.Valid I ω θ L E) (h : Aligned p q)
    {a b} (ha : M.mem a p.support) (hb : M.mem b q.support)
    (eq : SameRow p.rows a q.rows b) :
    ∃ s, State.Valid I ω θ L E s ∧ s.Extends p ∧ s.Extends q ∧ s.height = p.height ∧
      M.mem a s.support ∧ M.mem b s.support ∧ SameRow s.rows a s.rows b := by
  obtain ⟨s,hs,sp,sq,ht,_⟩ := h.amalgamate Z params hp hq
  refine ⟨s,hs,sp,sq,ht,sp.2.1 a ha,sq.2.1 b hb,fun j c => ⟨?_,?_⟩⟩
  · intro ac
    have jp : M.mem j p.height := ht ▸ (hs.rect.bounds ac).2.1
    exact sq.row ((eq j c).mp (sp.old hp hs ha jp ac))
  · intro bc
    have jq : M.mem j q.height := (ht.trans h.height.symm) ▸ (hs.rect.bounds bc).2.1
    exact sp.row ((eq j c).mpr (sq.old hq hs hb jq bc))

end Erdos739.Prep
