module

public import Erdos739.QTop

@[expose] public section

/-!
# The graph order as a set in the ground model

A code pairs the length with a triple of relations. In particular, Q
does not contain different copies of a condition for different choices
of clubs at its marks or enumerations of its tests.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}

set_predicate Pack / pack_m (x ρ A P D) in M :=
  ⟪∃ t, kpair0_sat_l(x,ρ,t) ∧ Prep.Triple(t,A,P,D)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Positive / positive_m[𝒞] (ω θ L x) in M using I :=
  ⟪∃ ρ A P D, Pack(x,ρ,A,P,D) ∧ Legal(ω,θ,L,ρ,A,P,D)⟫

set_predicate Refines / refines_m[𝒞] (y x) in M using I :=
  ⟪∃ σ F S H ρ A P D, Pack(y,σ,F,S,H) ∧ Pack(x,ρ,A,P,D) ∧
    Stronger(σ,F,S,H,ρ,A,P,D)⟫
end

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {B R z : M.Domain}

def State.Code (p : State M) (x : M.Domain) : Prop :=
  Pack x p.length p.graph p.labels p.records

theorem State.code_exists (Z : M.Models ZF) (p : State M) : ∃ x, p.Code x := by
  obtain ⟨t, ht⟩ := Prep.Triple.exists Z p.graph p.labels p.records
  obtain ⟨x, hx⟩ := (kp_pair_l (ZF.modelsKP Z)).total p.length t
  exact ⟨x, t, hx, ht⟩

theorem State.Code.unique (h : p.Code x) (k : q.Code x) : p = q := by
  obtain ⟨_, h₁, h₂⟩ := h
  obtain ⟨_, k₁, k₂⟩ := k
  cases p
  cases q
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M h₁ k₁
  obtain ⟨rfl, rfl, rfl⟩ := Prep.Triple.unique h₂ k₂
  rfl

theorem State.Code.ne_zero (h : p.Code x) (empty : ∀ a, ¬ M.mem a z) : x ≠ z := by
  obtain ⟨_, ⟨s, _, _, _, pair⟩, _⟩ := h
  exact fun eq => empty s (eq ▸ (pair s).mpr (.inl rfl))

theorem positive_iff :
    Positive I ω θ L x ↔ ∃ p : State M, p.Code x ∧ p.Valid I ω θ L := by
  constructor
  · rintro ⟨ρ, A, P, D, code, ok⟩
    exact ⟨⟨ρ,A,P,D⟩, code, ok⟩
  · rintro ⟨s, code, ok⟩
    exact ⟨_, _, _, _, code, ok⟩

theorem refines_iff (hy : q.Code y) (hx : p.Code x) :
    Refines I y x ↔ q.Extends I p := by
  constructor
  · rintro ⟨σ, F, S, H, ρ, A, P, D, ky, kx, le⟩
    have eqy := hy.unique (q := ⟨σ,F,S,H⟩) ky
    have eqx := hx.unique (q := ⟨ρ,A,P,D⟩) kx
    subst q p
    exact le
  · exact fun le => ⟨_, _, _, _, _, _, _, _, hy, hx, le⟩

theorem State.Valid.tables (Z : M.Models ZF) (o : M.IsOrdinal L) (h : Valid I ω θ L p)
    {X Y : M.Domain} (square : M.IsCartesianProduct I X Y Y) (sub : M.MemberSubset p.length Y) :
    M.MemberSubset p.graph X ∧ M.MemberSubset p.labels X ∧ M.MemberSubset p.records X := by
  have below a t (tr : M.mem t p.length) (at' : M.mem a t) :=
    sub a ((o.mem h.1).transitive t tr a at')
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, t, code⟩ := h.tops.1 v hv
    obtain ⟨tr, at', _⟩ := h.ladders.1 a t ⟨v,code,hv⟩
    exact (square v).mpr ⟨a, below a t tr at', t, sub t tr, code⟩
  · intro v hv
    obtain ⟨t, c, code⟩ := h.tops.2.2.1.1 v hv
    obtain ⟨tr, ct⟩ := h.tops.label (o.mem h.1) (y := t) (b := c) ⟨v,code,hv⟩
    exact (square v).mpr ⟨t, sub t tr, c, below c t tr ct, code⟩
  · intro v hv
    obtain ⟨a, t, code⟩ := h.recs.1 v hv
    have at' : M.PairMember I a t p.records := ⟨v,code,hv⟩
    obtain ⟨tr, _, _, _, _, _, read, seq, ran, _⟩ := h.recs.2 t ⟨a,at'⟩
    have lt := (seq.range_isCofinalSubset Z.1 ran).2.1 a ((read a).mpr at')
    exact (square v).mpr ⟨a, below a t tr lt, t, sub t tr, code⟩

theorem positive_set (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    (ω θ : M.Domain) (o : M.IsOrdinal L) :
    ∃ C, ∀ x, M.mem x C ↔ Positive I ω θ L x := by
  obtain ⟨X, sq⟩ := ZF.exists_cartesianProduct Z I L L
  obtain ⟨Y, pow⟩ := ZF.exists_powerSet Z X
  obtain ⟨V, tri⟩ := Prep.triple_space Z Y Y Y
  obtain ⟨W, prod⟩ := ZF.exists_cartesianProduct Z (kp_pair_l (ZF.modelsKP Z)) L V
  obtainₛ C, has := ⟪x ∈ W | Positive(ω,θ,L,x)⟫ using I
  refine ⟨C, fun x => (has x).trans ⟨And.right, fun hx => ⟨?_, hx⟩⟩⟩
  obtain ⟨s, ⟨t, code, data⟩, h⟩ := positive_iff.mp hx
  obtain ⟨f,g,d⟩ := h.tables Z o sq (o.transitive _ h.1)
  exact (prod x).mpr ⟨_, h.1, t, (tri t).mpr ⟨_, (pow _).mpr f, _, (pow _).mpr g,
    _, (pow _).mpr d, data⟩, code⟩

/-- A set-sized presentation of Q, with the extra zero adjoined. -/
structure Presentation (I : 𝒞.Interpretation M) (ω θ L B R z : M.Domain) : Prop where
  zero : ∀ x, ¬ M.mem x z
  carrier : ∀ x, M.mem x B ↔ Positive I ω θ L x ∨ x = z
  read : ∀ y x, M.PairMember I y x R ↔ M.mem y B ∧ M.mem x B ∧ (y = z ∨ Refines I y x)

theorem order_exists (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    (ω θ : M.Domain) (o : M.IsOrdinal L) :
    ∃ B R z, Presentation I ω θ L B R z := by
  obtain ⟨C, pos⟩ := positive_set Z I ω θ o
  obtain ⟨zero, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtainₛ B, hb := ⟪C ∪ {zero}⟫
  obtainₛ R, _rel, read := ⟪y, x ∈ B | y = zero ∨ Refines(y,x)⟫ using I
  exact ⟨B, R, zero, empty, fun x => (hb x).trans (or_congr (pos x) Iff.rfl), read⟩

namespace Presentation
variable {Z : M.Models ZFC} (O : Presentation (pairs Z) ω θ L B R z)
include O

theorem unpack (xb : M.mem x B) (xn : x ≠ z) :
    ∃ p : State M, p.Code x ∧ p.Valid (pairs Z) ω θ L :=
  positive_iff.mp (((O.carrier x).mp xb).resolve_right xn)

theorem pack (hx : p.Code x) (hp : p.Valid (pairs Z) ω θ L) : M.mem x B ∧ x ≠ z :=
  ⟨(O.carrier x).mpr (.inl (positive_iff.mpr ⟨p, hx, hp⟩)), hx.ne_zero O.zero⟩

theorem le (hy : q.Code y) (hx : p.Code x) (e : Entry_d M y x R) : q.Extends (pairs Z) p :=
  (refines_iff (I := pairs Z) hy hx).mp (((O.read y x).mp e).2.2.resolve_left (hy.ne_zero O.zero))

theorem below (hy : q.Code y) (hq : q.Valid (pairs Z) ω θ L) (hx : p.Code x)
    (hp : p.Valid (pairs Z) ω θ L) (le : q.Extends (pairs Z) p) : Below_d M B R z y x := by
  obtain ⟨yb, yn⟩ := O.pack hy hq
  exact ⟨yb, yn, (O.read y x).mpr ⟨yb, (O.pack hx hp).1, .inr ((refines_iff (I := pairs Z) hy hx).mpr le)⟩⟩

theorem order : Cond_order_d M B R z := by
  have res a b (ab : Entry_d M a b R) (an : a ≠ z) : b ≠ z := by
    obtain ⟨_, _, _, _, d, A, P, D, _, h, _⟩ :=
      ((O.read a b).mp ab).2.2.resolve_left an
    exact State.Code.ne_zero (p := ⟨d,A,P,D⟩) h O.zero
  constructor
  · intro a ha
    refine (O.read a a).mpr ⟨ha, ha, ?_⟩
    by_cases az : a = z
    · exact .inl az
    obtain ⟨s, hs, _⟩ := O.unpack ha az
    exact .inr ((refines_iff (I := pairs Z) hs hs).mpr (State.Extends.refl (pairs Z) s))
  · intro a b c ha hb hc ab bc
    refine (O.read a c).mpr ⟨ha, hc, ?_⟩
    by_cases az : a = z
    · exact .inl az
    have bz := res a b ab az
    obtain ⟨_, ka, _⟩ := O.unpack ha az
    obtain ⟨_, kb, _⟩ := O.unpack hb bz
    obtain ⟨_, kc, _⟩ := O.unpack hc (res b c bc bz)
    exact .inr ((refines_iff (I := pairs Z) ka kc).mpr ((O.le ka kb ab).trans (O.le kb kc bc)))
  · exact fun a _ az => Classical.byContradiction fun an => res a z az an rfl

end Presentation
end Erdos739.Q
