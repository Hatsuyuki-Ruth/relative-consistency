module

public import Erdos739.PrepUnion

@[expose] public section

/-!
# Internal countable closure of the preparation forcing

Only sequences coded by a set function of the ground model are used here.
The union construction also retains the exact suprema of the two lengths.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel

set_predicate Frame / frame_m (f i d A F l D) in M :=
  ⟪∃ x, entry_sat_l(i,x,f) ∧ Pack(x,d,A,F,l,D)⟫

def At (f i : M.Domain) (p : State M) : Prop :=
  Frame f i p.height p.support p.rows p.length p.guesses

def InChain (f : M.Domain) (p : State M) : Prop := ∃ i, At f i p

variable {ω θ L E B R z f i : M.Domain} {p q : State M} {Z : M.Models ZFC}
  (O : ProductOrder (pairs Z) ω θ L E B R z) (hf : Chain_d (pairs Z) B R z ω f)

include hf

theorem at_unique (h : At f i p) (k : At f i q) : p = q := by
  obtain ⟨x, hx, px⟩ := h
  obtain ⟨y, hy, qy⟩ := k
  have eq := hf.1.1.2 i x y hx hy
  subst y
  exact State.Code.unique (p := p) (q := q) px qy

include O

theorem at_exists (hi : M.mem i ω) : ∃ p, At f i p := by
  obtain ⟨x, xb, ix⟩ := hf.1.2.2 i hi
  obtain ⟨s, sx, _⟩ := O.unpack xb (hf.2.1 i x ix)
  exact ⟨s, x, ix, sx⟩

theorem chain_valid (p : State M) (cp : InChain f p) : p.Valid (pairs Z) ω θ L E := by
  obtain ⟨i, x, ix, px⟩ := cp
  obtain ⟨s, sx, ok⟩ := O.unpack (hf.1.output_mem_of_pairMember ix) (hf.2.1 i x ix)
  have eq := sx.unique (q := p) px
  exact eq ▸ ok

theorem chain_directed (params : Parameters (pairs Z) ω θ L E) : Directed (InChain f) := by
  intro p cp q cq
  obtain ⟨i, x, ix, px⟩ := cp
  obtain ⟨j, y, jy, qy⟩ := cq
  have zf := ZFC.models_zf_l Z
  have lower := chain_lower_l O.order zf params.omega hf
  have ord := params.omega.isOrdinal (ZF.modelsKP zf)
  have rp := State.Extends.refl p
  have rq := State.Extends.refl q
  rcases ord.compare_eq_l zf.1 (hf.1.input_mem_of_pairMember ix)
      (hf.1.input_mem_of_pairMember jy) with eq | ij | ji
  · subst j
    have e := at_unique hf (p := p) (q := q) (i := i) ⟨x,ix,px⟩ ⟨y,jy,qy⟩
    subst q
    exact ⟨p, ⟨i,x,ix,px⟩, rp, rp⟩
  · exact ⟨q, ⟨j,y,jy,qy⟩, O.le qy px (lower i j x y ij ix jy), rq⟩
  · exact ⟨p, ⟨i,x,ix,px⟩, rp, O.le px qy (lower j i y x ji jy ix)⟩

private def Projection (f : M.Domain) (field : State M → M.Domain) (i y : M.Domain) : Prop :=
  ∃ d A F l D, Frame f i d A F l D ∧ field ⟨d,A,F,l,D⟩ = y

private theorem total_field (field : State M → M.Domain) :
    ∀ i, M.mem i ω → ∃ y, Projection f field i y := by
  intro i hi
  obtain ⟨s, hs⟩ := at_exists O hf hi
  exact ⟨field s, _, _, _, _, _, hs, rfl⟩

omit O in
private theorem unique_field (field : State M → M.Domain) :
    ∀ i, M.mem i ω → ∀ y w, Projection f field i y → Projection f field i w → y = w := by
  rintro i _ _ _ ⟨d,A,F,l,D,h,rfl⟩ ⟨d',A',F',l',D',k,rfl⟩
  exact congrArg field (at_unique hf (i := i) (p := ⟨d,A,F,l,D⟩) (q := ⟨d',A',F',l',D'⟩) h k)

omit O in
private theorem collect {Y g : M.Domain}
    (params : Parameters (pairs Z) ω θ L E) (field : State M → M.Domain)
    (image : ∀ y, M.mem y Y ↔ ∃ i, M.mem i ω ∧ Projection f field i y)
    (fn : M.IsSetFunctionFromTo (pairs Z) g ω Y)
    (graph : ∀ i y, Entry_d M i y g ↔ M.mem i ω ∧ Projection f field i y) :
    ∃ U, FieldUnion (InChain f) field U ∧
      ((∀ p, InChain f p → M.CardinalLessOrEqual (pairs Z) (field p) ω) →
        M.CardinalLessOrEqual (pairs Z) U ω) := by
  have zf := ZFC.models_zf_l Z
  have spec : ∀ y, M.mem y Y ↔ ∃ p, InChain f p ∧ field p = y := by
    intro y
    rw [image y]
    constructor
    · rintro ⟨i, _, d,A,F,l,D,h,eq⟩
      exact ⟨⟨d,A,F,l,D⟩, ⟨i,h⟩, eq⟩
    · rintro ⟨s, ⟨i,h⟩, rfl⟩
      exact ⟨i, hf.1.input_mem_of_pairMember h.choose_spec.1, _, _, _, _, _, h, rfl⟩
  have small := ZFC.surjection_bound_l (pairs Z) Z fn (by
    intro y hy
    obtain ⟨i, hi, h⟩ := (image y).mp hy
    exact ⟨i, hi, (graph i y).mpr ⟨hi,h⟩⟩)
  obtainₛ U, union := ⟪⋃ Y⟫
  refine ⟨U, ?_, ?_⟩
  · intro x
    rw [union x]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨p, cp, rfl⟩ := (spec y).mp hy
      exact ⟨p, cp, hxy⟩
    · rintro ⟨p, cp, hx⟩
      exact ⟨_, (spec _).mpr ⟨p, cp, rfl⟩, hx⟩
  · intro count
    apply ZFC.countable_union_l (pairs Z) Z params.omega small union
    intro y hy
    obtain ⟨p, cp, rfl⟩ := (spec y).mp hy
    exact count p cp

theorem chain_union (params : Parameters (pairs Z) ω θ L E) :
    ∃ u : State M, UnionState (InChain f) u ∧ u.Valid (pairs Z) ω θ L E ∧
      ∀ p, InChain f p → u.Extends p := by
  have zf := ZFC.models_zf_l Z
  let J := pairs Z
  have ok := chain_valid O hf
  have dir := chain_directed O hf params
  obtainₛ Y0, im0, g0, fn0, gr0 :=
    ⟪i ∈ ω ↦ y | ∃ d A T l D, Frame(f,i,d,A,T,l,D) ∧ d = y⟫ using J
  case total => exact total_field O hf State.height
  case unique => exact unique_field hf State.height
  obtain ⟨U0, un0, small0⟩ := collect hf params State.height im0 fn0 gr0
  obtainₛ Y1, im1, g1, fn1, gr1 :=
    ⟪i ∈ ω ↦ y | ∃ d A T l D, Frame(f,i,d,A,T,l,D) ∧ A = y⟫ using J
  case total => exact total_field O hf State.support
  case unique => exact unique_field hf State.support
  obtain ⟨U1, un1, small1⟩ := collect hf params State.support im1 fn1 gr1
  obtainₛ Y2, im2, g2, fn2, gr2 :=
    ⟪i ∈ ω ↦ y | ∃ d A T l D, Frame(f,i,d,A,T,l,D) ∧ T = y⟫ using J
  case total => exact total_field O hf State.rows
  case unique => exact unique_field hf State.rows
  obtain ⟨U2, un2, _⟩ := collect hf params State.rows im2 fn2 gr2
  obtainₛ Y3, im3, g3, fn3, gr3 :=
    ⟪i ∈ ω ↦ y | ∃ d A T l D, Frame(f,i,d,A,T,l,D) ∧ l = y⟫ using J
  case total => exact total_field O hf State.length
  case unique => exact unique_field hf State.length
  obtain ⟨U3, un3, small3⟩ := collect hf params State.length im3 fn3 gr3
  obtainₛ Y4, im4, g4, fn4, gr4 :=
    ⟪i ∈ ω ↦ y | ∃ d A T l D, Frame(f,i,d,A,T,l,D) ∧ D = y⟫ using J
  case total => exact total_field O hf State.guesses
  case unique => exact unique_field hf State.guesses
  obtain ⟨U4, un4, _⟩ := collect hf params State.guesses im4 fn4 gr4
  let u : State M := ⟨U0,U1,U2,U3,U4⟩
  have un : UnionState (InChain f) u := ⟨un0, un1, un2, un3, un4⟩
  have count (a) (ha : M.mem a θ) :=
    (params.theta.2 a (params.theta.1.mem ha)).mp ha
  refine ⟨u, un, un.valid dir ok zf params ?_ ?_ ?_, fun _ => un.lower dir ok⟩
  · exact small0 fun s cs => count _ (ok s cs).1
  · exact small1 fun s cs => (ok s cs).2.2.1
  · exact small3 fun s cs => count _ (ok s cs).len

omit hf in
theorem ProductOrder.closed (params : Parameters (pairs Z) ω θ L E) :
    Closed_d (pairs Z) B R z ω := by
  intro f hf
  obtain ⟨u, _, hu, lower⟩ := chain_union O hf params
  obtain ⟨x, xu⟩ := u.code_exists (ZFC.models_zf_l Z)
  obtain ⟨xb, xn⟩ := O.pack xu hu
  refine ⟨x, xb, xn, ?_⟩
  intro i y iy
  obtain ⟨s, sy, hs⟩ := O.unpack (hf.1.output_mem_of_pairMember iy) (hf.2.1 i y iy)
  exact (O.below xu hu sy hs (lower s ⟨i, y, iy, sy⟩)).2.2

end Erdos739.Prep
