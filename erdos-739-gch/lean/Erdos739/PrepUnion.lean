module

public import Erdos739.PrepExtend

@[expose] public section

/-!
# Directed unions of preparation conditions

First check the combinatorics of the union. The separate closure argument
constructs its five fields internally and proves the size bounds.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}

def Directed (C : State M → Prop) : Prop :=
  ∀ p, C p → ∀ q, C q → ∃ r, C r ∧ r.Extends p ∧ r.Extends q

def FieldUnion (C : State M → Prop) (field : State M → M.Domain) (U : M.Domain) : Prop :=
  ∀ x, M.mem x U ↔ ∃ p, C p ∧ M.mem x (field p)

structure UnionState (C : State M → Prop) (u : State M) : Prop where
  heights : FieldUnion C State.height u.height
  supports : FieldUnion C State.support u.support
  rows : FieldUnion C State.rows u.rows
  lengths : FieldUnion C State.length u.length
  guesses : FieldUnion C State.guesses u.guesses

variable {C : State M → Prop} {u : State M} {field : State M → M.Domain} {U : M.Domain}

theorem FieldUnion.sub (h : FieldUnion C field U) (cp : C p) : M.MemberSubset (field p) U :=
  fun _ hx => (h _).mpr ⟨p, cp, hx⟩

theorem FieldUnion.cell (h : FieldUnion C field U) {a j c} :
    Cell U a j c ↔ ∃ p, C p ∧ Cell (field p) a j c := by
  constructor
  · rintro ⟨t, ht, code⟩
    obtain ⟨s, hs, ts⟩ := (h t).mp ht
    exact ⟨s, hs, t, ts, code⟩
  · exact fun ⟨_, cp, hc⟩ => hc.mono (h.sub cp)

theorem FieldUnion.ordinal (Z : M.Models ZF) (h : FieldUnion C field U)
    (o : ∀ p, C p → M.IsOrdinal (field p)) : M.IsOrdinal U := by
  apply KP.ordinal_of_transitive_l (ZF.modelsKP Z)
  · intro a ha b ba
    obtain ⟨s, hs, sa⟩ := (h a).mp ha
    exact h.sub hs b ((o s hs).transitive a sa b ba)
  · intro a ha
    obtain ⟨s, hs, sa⟩ := (h a).mp ha
    exact (o s hs).mem sa

namespace UnionState
variable (un : UnionState C u) (dir : Directed C) (ok : ∀ p, C p → p.Valid I ω θ L E)
include un dir

/-- Two entries at arbitrary stages and an arbitrary third stage are
simultaneously present at a common refinement. -/
theorem together {a b i j c k} (cp : C p)
    (ha : Cell u.rows a i c) (hb : Cell u.rows b j k) :
    ∃ r, C r ∧ r.Extends p ∧ Cell r.rows a i c ∧ Cell r.rows b j k := by
  obtain ⟨s, cs, hs⟩ := un.rows.cell.mp ha
  obtain ⟨t, ct, ht⟩ := un.rows.cell.mp hb
  obtain ⟨v, cv, vs, vt⟩ := dir s cs t ct
  obtain ⟨r, cr, rp, rv⟩ := dir p cp v cv
  exact ⟨r, cr, rp, rv.row (vs.row hs), rv.row (vt.row ht)⟩

include ok
theorem rectangle : Rectangle u.height u.support u.rows E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, cs, ts⟩ := (un.rows t).mp ht
    obtain ⟨a, ha, j, hj, c, hc, code⟩ := (ok s cs).rect.1 t ts
    exact ⟨a, un.supports.sub cs a ha, j, un.heights.sub cs j hj, c, hc, code⟩
  · intro a ha j hj
    obtain ⟨s, cs, sa⟩ := (un.supports a).mp ha
    obtain ⟨t, ct, tj⟩ := (un.heights j).mp hj
    obtain ⟨r, cr, rs, rt⟩ := dir s cs t ct
    obtain ⟨c, h⟩ := (ok r cr).rect.2.1 a (rs.2.1 a sa) j (rt.1 j tj)
    exact ⟨c, un.rows.cell.mpr ⟨r, cr, h⟩⟩
  · intro a j c k hc hk
    obtain ⟨s, cs, sc⟩ := un.rows.cell.mp hc
    obtain ⟨t, ct, tk⟩ := un.rows.cell.mp hk
    obtain ⟨r, cr, rs, rt⟩ := dir s cs t ct
    exact (ok r cr).rect.2.2.1 a j c k (rs.row sc) (rt.row tk)
  · intro a b j c ac bc i ij k ak
    obtain ⟨s, cs, sk⟩ := un.rows.cell.mp ak
    obtain ⟨r, cr, rs, rc, rc'⟩ := un.together dir cs ac bc
    exact un.rows.cell.mpr ⟨r, cr, (ok r cr).rect.2.2.2 a b j c rc rc' i ij k (rs.row sk)⟩

theorem triangle : Guesses u.length u.guesses := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, cs, ts⟩ := (un.guesses t).mp ht
    obtain ⟨i, hi, j, hj, c, hc, code⟩ := (ok s cs).tri.1 t ts
    exact ⟨i, un.lengths.sub cs i hi, j, hj, c, hc, code⟩
  · intro i hi j ji
    obtain ⟨s, cs, si⟩ := (un.lengths i).mp hi
    obtain ⟨c, h⟩ := (ok s cs).tri.2.1 i si j ji
    exact ⟨c, un.guesses.cell.mpr ⟨s, cs, h⟩⟩
  · intro a j c k hc hk
    obtain ⟨s, cs, sc⟩ := un.guesses.cell.mp hc
    obtain ⟨t, ct, tk⟩ := un.guesses.cell.mp hk
    obtain ⟨r, cr, rs, rt⟩ := dir s cs t ct
    exact (ok r cr).tri.2.2 a j c k (rs.guess sc) (rt.guess tk)

theorem lower (cp : C p) : u.Extends p := by
  refine ⟨un.heights.sub cp, un.supports.sub cp, un.rows.sub cp, un.lengths.sub cp,
    un.guesses.sub cp, ?_⟩
  intro a ha b hb j _ jp c ac bc
  obtain ⟨r, cr, rp, rc, rc'⟩ := un.together dir cp ac bc
  have jr := ((ok r cr).rect.bounds rc).2.1
  exact rp.2.2.2.2.2 a ha b hb j jr jp c rc rc'

theorem valid (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hs : M.CardinalLessOrEqual I u.height ω)
    (ss : M.CardinalLessOrEqual I u.support ω)
    (ls : M.CardinalLessOrEqual I u.length ω) : u.Valid I ω θ L E := by
  have ord := params.theta.1
  have oh := un.heights.ordinal Z (fun p cp => ord.mem (ok p cp).1)
  have ol := un.lengths.ordinal Z (fun p cp => ord.mem (ok p cp).len)
  refine ⟨(params.theta.2 _ oh).mpr hs, ?_, ss, un.rectangle dir ok,
    (params.theta.2 _ ol).mpr ls, un.triangle dir ok⟩
  intro x hx
  obtain ⟨s, cs, sx⟩ := (un.supports x).mp hx
  exact (ok s cs).2.1 x sx

end UnionState
end Erdos739.Prep
