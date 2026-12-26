module

public import Erdos739.PrepData

@[expose] public section

/-!
# Coding the preparation order in the ground model

A condition is the Kuratowski pair of (δ,(A,F)) and (ℓ,D).
The extra zero is the empty set, distinct from the empty condition.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel

set_predicate Pack / pack_m (x d A F l D) in M :=
  ⟪∃ r s, kpair0_sat_l(x,r,s) ∧ Triple(r,d,A,F) ∧ kpair0_sat_l(s,l,D)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Positive / positive_m[𝒞] (ω θ L E x) in M using I :=
  ⟪∃ d A F l D, Pack(x,d,A,F,l,D) ∧ Legal(ω,θ,L,E,d,A,F,l,D)⟫

end

set_predicate Refines / refines_m (y x) in M :=
  ⟪∃ h X P n Q d A F l D, Pack(y,h,X,P,n,Q) ∧ Pack(x,d,A,F,l,D) ∧
    Stronger(h,X,P,n,Q,d,A,F,l,D)⟫

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z x y : M.Domain} {p q : State M}

def State.Code (p : State M) (x : M.Domain) : Prop :=
  Pack x p.height p.support p.rows p.length p.guesses

theorem State.code_exists (Z : M.Models ZF) (p : State M) : ∃ x, p.Code x := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨r, hr⟩ := Triple.exists Z p.height p.support p.rows
  obtain ⟨s, hs⟩ := J.total p.length p.guesses
  obtain ⟨x, hx⟩ := J.total r s
  exact ⟨x, r, s, hx, hr, hs⟩

theorem State.Code.unique (h : p.Code x) (k : q.Code x) : p = q := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := h
  obtain ⟨_, _, k₁, k₂, k₃⟩ := k
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M h₁ k₁
  cases p
  cases q
  obtain ⟨rfl, rfl, rfl⟩ := Triple.unique h₂ k₂
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M h₃ k₃
  rfl

theorem State.Code.ne_zero (h : p.Code x) (empty : ∀ a, ¬ M.mem a z) : x ≠ z := by
  obtain ⟨_, _, ⟨s, _, _, _, pair⟩, _⟩ := h
  exact fun eq => empty s (eq ▸ (pair s).mpr (.inl rfl))

theorem positive_iff :
    Positive I ω θ L E x ↔ ∃ p : State M, p.Code x ∧ p.Valid I ω θ L E := by
  constructor
  · rintro ⟨d, A, F, l, D, code, ok⟩
    exact ⟨⟨d,A,F,l,D⟩, code, ok⟩
  · rintro ⟨s, code, ok⟩
    exact ⟨_, _, _, _, _, code, ok⟩

theorem refines_iff (hy : q.Code y) (hx : p.Code x) :
    Refines y x ↔ q.Extends p := by
  constructor
  · rintro ⟨h, X, P, n, Q, d, A, F, l, D, ky, kx, le⟩
    have eqy := hy.unique (q := ⟨h,X,P,n,Q⟩) ky
    have eqx := hx.unique (q := ⟨d,A,F,l,D⟩) kx
    subst q p
    exact le
  · exact fun le => ⟨_, _, _, _, _, _, _, _, _, _, hy, hx, le⟩

/-- A set bounding the triples on three given coordinate sets. -/
theorem triple_space (Z : M.Models ZF) (X Y W : M.Domain) :
    ∃ P, ∀ t, M.mem t P ↔ ∃ a, M.mem a X ∧ ∃ j, M.mem j Y ∧ ∃ c, M.mem c W ∧ Triple t a j c := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨V, hV⟩ := ZF.exists_cartesianProduct Z J Y W
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z J X V
  refine ⟨P, fun t => ?_⟩
  rw [hP t]
  constructor
  · rintro ⟨a, ax, v, hv, tv⟩
    obtain ⟨j, jy, c, cw, vc⟩ := (hV v).mp hv
    exact ⟨a, ax, j, jy, c, cw, v, tv, vc⟩
  · rintro ⟨a, ax, j, jy, c, cw, v, tv, vc⟩
    exact ⟨a, ax, v, (hV v).mpr ⟨j, jy, c, cw, vc⟩, tv⟩

/-- A product of power sets suffices to bound every legal condition. -/
theorem positive_set (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    (ω L E : M.Domain) (o : M.IsOrdinal θ) :
    ∃ C, ∀ x, M.mem x C ↔ Positive I ω θ L E x := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨X, xs⟩ := triple_space Z L θ E
  obtain ⟨Y, ys⟩ := triple_space Z θ θ θ
  obtain ⟨A₀, asub⟩ := ZF.exists_powerSet Z L
  obtain ⟨F₀, fsub⟩ := ZF.exists_powerSet Z X
  obtain ⟨D₀, dsub⟩ := ZF.exists_powerSet Z Y
  obtain ⟨U, left⟩ := triple_space Z θ A₀ F₀
  obtain ⟨V, right⟩ := ZF.exists_cartesianProduct Z J θ D₀
  obtain ⟨W, both⟩ := ZF.exists_cartesianProduct Z J U V
  obtainₛ C, has := ⟪x ∈ W | Positive(ω,θ,L,E,x)⟫ using I
  refine ⟨C, fun x => (has x).trans ⟨And.right, fun hx => ⟨?_, hx⟩⟩⟩
  obtain ⟨d, A, F, l, D, ⟨r, s, code, first, second⟩,
    dt, al, _, rect, lt, tri⟩ := hx
  have ff := (fsub F).mpr (by
    intro t ht
    obtain ⟨a, ha, j, hj, c, hc, ct⟩ := rect.1 t ht
    exact (xs t).mpr ⟨a, al a ha, j, o.transitive d dt j hj, c, hc, ct⟩)
  have dd := (dsub D).mpr (by
    intro t ht
    obtain ⟨i, hi, j, hj, c, hc, ct⟩ := tri.1 t ht
    have it := o.transitive l lt i hi
    exact (ys t).mpr ⟨i, it, j, o.transitive i it j hj, c, o.transitive i it c hc, ct⟩)
  exact (both x).mpr ⟨r, (left r).mpr ⟨d, dt, A, (asub A).mpr al, F, ff, first⟩,
    s, (right s).mpr ⟨l, lt, D, dd, second⟩, code⟩

/-- A set-sized presentation of the product, with the extra zero adjoined. -/
structure ProductOrder (I : 𝒞.Interpretation M) (ω θ L E B R z : M.Domain) : Prop where
  zero : ∀ x, ¬ M.mem x z
  carrier : ∀ x, M.mem x B ↔ Positive I ω θ L E x ∨ x = z
  read : ∀ y x, Entry_d M y x R ↔ M.mem y B ∧ M.mem x B ∧ (y = z ∨ Refines y x)

theorem product_exists (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    (ω L E : M.Domain) (o : M.IsOrdinal θ) :
    ∃ B R z, ProductOrder I ω θ L E B R z := by
  obtain ⟨C, pos⟩ := positive_set Z I ω L E o
  obtain ⟨zero, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtainₛ B, hb := ⟪C ∪ {zero}⟫
  obtainₛ R, _rel, read := ⟪y, x ∈ B | y = zero ∨
    Refines(y,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨B, R, zero, empty, fun x => (hb x).trans (or_congr (pos x) Iff.rfl), read⟩

namespace ProductOrder
variable (O : ProductOrder I ω θ L E B R z)
include O

theorem unpack (xb : M.mem x B) (xn : x ≠ z) :
    ∃ p : State M, p.Code x ∧ p.Valid I ω θ L E :=
  positive_iff.mp (((O.carrier x).mp xb).resolve_right xn)

theorem pack (hx : p.Code x) (hp : p.Valid I ω θ L E) : M.mem x B ∧ x ≠ z :=
  ⟨(O.carrier x).mpr (.inl (positive_iff.mpr ⟨p, hx, hp⟩)), hx.ne_zero O.zero⟩

theorem le (hy : q.Code y) (hx : p.Code x) (e : Entry_d M y x R) : q.Extends p :=
  (refines_iff hy hx).mp (((O.read y x).mp e).2.2.resolve_left (hy.ne_zero O.zero))

theorem below (hy : q.Code y) (hq : q.Valid I ω θ L E) (hx : p.Code x)
    (hp : p.Valid I ω θ L E) (le : q.Extends p) : Below_d M B R z y x := by
  obtain ⟨yb, yn⟩ := O.pack hy hq
  exact ⟨yb, yn, (O.read y x).mpr ⟨yb, (O.pack hx hp).1, .inr ((refines_iff hy hx).mpr le)⟩⟩

theorem order : Cond_order_d M B R z := by
  have res a b (ab : Entry_d M a b R) (an : a ≠ z) : b ≠ z := by
    obtain ⟨_, _, _, _, _, d, A, F, l, D, _, h, _⟩ :=
      ((O.read a b).mp ab).2.2.resolve_left an
    exact State.Code.ne_zero (p := ⟨d,A,F,l,D⟩) h O.zero
  constructor
  · intro a ha
    refine (O.read a a).mpr ⟨ha, ha, ?_⟩
    by_cases az : a = z
    · exact .inl az
    obtain ⟨s, hs, _⟩ := O.unpack ha az
    exact .inr ((refines_iff hs hs).mpr (.refl s))
  · intro a b c ha hb hc ab bc
    refine (O.read a c).mpr ⟨ha, hc, ?_⟩
    by_cases az : a = z
    · exact .inl az
    have bz := res a b ab az
    obtain ⟨_, ka, va⟩ := O.unpack ha az
    obtain ⟨_, kb, vb⟩ := O.unpack hb bz
    obtain ⟨_, kc, _⟩ := O.unpack hc (res b c bc bz)
    exact .inr ((refines_iff ka kc).mpr ((O.le ka kb ab).trans (O.le kb kc bc) vb va))
  · exact fun a _ az => Classical.byContradiction fun an => res a z az an rfl

end ProductOrder
end Erdos739.Prep
