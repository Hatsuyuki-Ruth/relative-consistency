module

public import Erdos739.PrepLift

@[expose] public section

/-! # Taking both unions inside the generic extension -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing
variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop}
  (r : Run M B R z G) (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (params : Parameters (pairs r.zfc) ω θ L E)

section
variable {H : M.Domain} {C : State M → Prop}
  (codes : ∀ x, M.mem x H → ∃ p, C p ∧ p.Code x)
  (realized : ∀ p, C p → ∃ x, M.mem x H ∧ p.Code x)

private def ReadField (field : State M → M.Domain) (x y : M.Domain) : Prop :=
  ∃ d A F l D, Pack x d A F l D ∧ field ⟨d,A,F,l,D⟩ = y

include codes in
private theorem total_read (field : State M → M.Domain) :
    ∀ x, M.mem x H → ∃ y, ReadField field x y := by
  intro x hx
  obtain ⟨p, _, px⟩ := codes x hx
  exact ⟨field p, _, _, _, _, _, px, rfl⟩

private theorem unique_read (H : M.Domain) (field : State M → M.Domain) :
    ∀ x, M.mem x H → ∀ y w, ReadField field x y → ReadField field x w → y = w := by
  rintro x _ _ _ ⟨d,A,F,l,D,h,rfl⟩ ⟨d',A',F',l',D',k,rfl⟩
  exact congrArg field (State.Code.unique (x := x)
    (p := ⟨d,A,F,l,D⟩) (q := ⟨d',A',F',l',D'⟩) h k)

include codes realized in
private theorem collect_table (Z : M.Models ZF) (field : State M → M.Domain) {Y}
    (image : ∀ y, M.mem y Y ↔ ∃ x, M.mem x H ∧ ReadField field x y) :
    ∃ U, FieldUnion C field U := by
  obtainₛ U, union := ⟪⋃ Y⟫
  refine ⟨U, fun t => ?_⟩
  rw [union t]
  constructor
  · rintro ⟨y,hy,ty⟩
    obtain ⟨x,hx,d,A,F,l,D,code,rfl⟩ := (image y).mp hy
    obtain ⟨p,cp,px⟩ := codes x hx
    have eq := px.unique (q := ⟨d,A,F,l,D⟩) code
    exact ⟨p, cp, eq.symm ▸ ty⟩
  · rintro ⟨p,cp,tp⟩
    obtain ⟨x,hx,px⟩ := realized p cp
    exact ⟨field p, (image _).mpr ⟨x,hx,_,_,_,_,_,px,rfl⟩, tp⟩

end

include O params

/-- The table entries in the extension come from individual conditions in
the generic. Conversely, every entry carried by such a condition survives. -/
theorem generic_union :
    ∃ F D, UnionState (Lifted r) ⟨r.j θ, r.j L, F, r.j θ, D⟩ := by
  have Z := ZFC.models_zf_l r.extZ
  obtain ⟨H, generic, _⟩ := r.gen.value_set_l (ZFC.models_zf_l r.zfc) r.order r.j r.ground
  have codes : ∀ x, r.N.mem x H → ∃ p, Lifted r p ∧ p.Code x := by
    intro x hx
    obtain ⟨y,gy,rfl⟩ := (generic x).mp hx
    obtain ⟨p,py,_⟩ := O.unpack (r.gen.proper y gy).1 (r.gen.proper y gy).2
    exact ⟨p.up r, ⟨p, ⟨y,gy,py⟩, rfl⟩, up_code r py⟩
  have realized : ∀ p, Lifted r p → ∃ x, r.N.mem x H ∧ p.Code x := by
    rintro _ ⟨p, ⟨x,gx,px⟩, rfl⟩
    exact ⟨r.j x, (generic _).mpr ⟨x,gx,rfl⟩, up_code r px⟩
  let I := pairs r.extZ
  obtainₛ Y, im, g, fn, gr := ⟪x ∈ H ↦ y | ∃ d A T l W, Pack(x,d,A,T,l,W) ∧ T = y⟫ using I
  case total => exact total_read codes State.rows
  case unique => exact unique_read H State.rows
  obtain ⟨F, rows⟩ := collect_table codes realized Z State.rows im
  obtainₛ V, im', g2, fn2, gr2 := ⟪x ∈ H ↦ y | ∃ d A T l W, Pack(x,d,A,T,l,W) ∧ W = y⟫ using I
  case total => exact total_read codes State.guesses
  case unique => exact unique_read H State.guesses
  obtain ⟨D, guesses⟩ := collect_table codes realized Z State.guesses im'
  refine ⟨F, D, ?_, ?_, rows, ?_, guesses⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := (r.full θ x).mp hx
      obtain ⟨p,cp,jp,_⟩ := chosen_coord r O params hj
      exact ⟨p.up r, ⟨p,cp,rfl⟩, r.mem.mpr jp⟩
    · rintro ⟨_, ⟨p,cp,rfl⟩, hx⟩
      exact up_subset r (params.theta.1.transitive _ (chosen_valid r O p cp).1) x hx
  · intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := (r.full L x).mp hx
      obtain ⟨p,cp,ap⟩ := chosen_index r O params ha
      exact ⟨p.up r, ⟨p,cp,rfl⟩, r.mem.mpr ap⟩
    · rintro ⟨_, ⟨p,cp,rfl⟩, hx⟩
      exact up_subset r (chosen_valid r O p cp).2.1 x hx
  · intro x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := (r.full θ x).mp hx
      obtain ⟨p,cp,_,jp⟩ := chosen_coord r O params hj
      exact ⟨p.up r, ⟨p,cp,rfl⟩, r.mem.mpr jp⟩
    · rintro ⟨_, ⟨p,cp,rfl⟩, hx⟩
      exact up_subset r (params.theta.1.transitive _ (chosen_valid r O p cp).len) x hx

end Erdos739.Prep
