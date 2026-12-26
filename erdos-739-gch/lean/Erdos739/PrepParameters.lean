module

public import Erdos739.PrepOrder
public import YesMetaZFC.SetTheory.Combinatorics.Splitting

@[expose] public section

/-! # Parameters and the empty condition of R × D -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

structure Parameters {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω θ L E : M.Domain) : Prop where
  omega : M.IsOmega ω
  theta : M.IsHartogsNumber I θ ω
  lambda : M.IsHartogsNumber I L θ
  even : ∀ n, M.mem n E ↔ M.mem n ω ∧ ∃ m, M.mem m ω ∧ M.IsOrdinalAddition I n m m

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}

theorem parameters_exist (Z : M.Models ZF) (I : 𝒞.Interpretation M) :
    ∃ ω θ L E, Parameters I ω θ L E := by
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  obtain ⟨θ, ht⟩ := ZF.exists_hartogsNumber Z I ω
  obtain ⟨L, hl⟩ := ZF.exists_hartogsNumber Z I θ
  obtainₛ E, even := ⟪n ∈ ω | ∃ m ∈ ω, Formula.satisfies_isOrdinalAddition_iff(n,m,m)⟫ using I
  exact ⟨ω, θ, L, E, hw, ht, hl, even⟩

namespace Parameters
variable (params : Parameters I ω θ L E)
include params

theorem omega_lt (Z : M.Models ZF) : M.mem ω θ :=
  mem_hartogs Z (params.omega.isOrdinal (ZF.modelsKP Z)) params.theta

theorem limit (Z : M.Models ZF) : M.IsLimitOrdinal θ :=
  ZF.infiniteCardinal_isLimitOrdinal Z I params.omega (ZF.omega_cardinal_l I Z params.omega)
    ⟨params.theta.isCardinal Z I,
      ZF.exists_inclusionInjection Z I (params.theta.1.transitive ω (params.omega_lt Z))⟩

/-- The even colours form a countably infinite set internally, even when
the ground model has nonstandard natural numbers. -/
theorem even_size (Z : M.Models ZF) : M.Equinumerous I ω E := by
  have sub : M.MemberSubset E ω := fun n h => ((params.even n).mp h).1
  apply sp_infinite_omega_l I Z params.omega sub
  intro finite
  obtain ⟨n, nw, bound⟩ := (fe_fin_iff_bound_l I Z params.omega sub).mp finite
  have onat := (params.omega.isOrdinal (ZF.modelsKP Z)).mem nw
  obtain ⟨c, sum, _⟩ := ZF.ordinalAddition_existsUnique Z I n onat
  have cw := ZF.ordinalAddition_mem_omega Z I params.omega nw nw sum
  have cn := bound c ((params.even c).mpr ⟨cw, n, nw, sum⟩)
  apply KP.mem_irrefl_d (ZF.modelsKP Z) n
  exact (ZF.ordinalAddition_left_eq_or_mem Z I onat sum).elim
    (fun e => e.symm ▸ cn) (onat.transitive c cn n)

theorem inject_colours (Z : M.Models ZF) {A} (small : M.CardinalLessOrEqual I A ω) :
    ∃ f, M.IsSetInjectionFromTo I f A E := by
  obtain ⟨j, hj⟩ := small
  obtain ⟨g, hg⟩ := params.even_size Z
  exact ZF.exists_compositionInjection Z I hj hg.1

theorem colour_exists (Z : M.Models ZF) : ∃ c, M.mem c E := by
  obtain ⟨e, _, ew⟩ := params.omega.1.1
  obtain ⟨g, hg⟩ := params.even_size Z
  obtain ⟨c, ce, _⟩ := hg.1.1.2.2 e ew
  exact ⟨c, ce⟩

theorem empty_state (Z : M.Models ZF) :
    ∃ p : State M, p.Valid I ω θ L E ∧ ∀ q : State M, q.Extends p := by
  obtain ⟨e, empty, ew⟩ := params.omega.1.1
  have et := params.theta.1.transitive ω (params.omega_lt Z) e ew
  have sub (A) : M.MemberSubset e A := fun x hx => (empty x hx).elim
  have single : Single e := fun _ _ _ _ ⟨x, hx, _⟩ => (empty x hx).elim
  have rect : Rectangle e e e E :=
    ⟨fun x hx => (empty x hx).elim, fun x hx => (empty x hx).elim, single,
      fun _ _ _ _ ⟨x, hx, _⟩ => (empty x hx).elim⟩
  have tri : Guesses e e :=
    ⟨fun x hx => (empty x hx).elim, fun x hx => (empty x hx).elim, single⟩
  exact ⟨⟨e,e,e,e,e⟩, ⟨et, sub L, ZF.exists_inclusionInjection Z I (sub ω), rect, et, tri⟩,
    fun q => ⟨sub _, sub _, sub _, sub _, sub _, fun x hx => (empty x hx).elim⟩⟩

end Parameters

/-- An actual ground order and a nonzero weakest condition, without GCH. -/
theorem presentation (Z : M.Models ZF) (params : Parameters I ω θ L E) :
    ∃ B R z top, ProductOrder I ω θ L E B R z ∧ Cond_order_d M B R z ∧
      M.mem top B ∧ top ≠ z ∧ ∀ x, M.mem x B → Entry_d M x top R := by
  obtain ⟨B, R, zero, ord⟩ := product_exists Z I ω L E params.theta.1
  obtain ⟨s, ok, weakest⟩ := params.empty_state Z
  obtain ⟨top, ht⟩ := s.code_exists Z
  obtain ⟨tb, tn⟩ := ord.pack ht ok
  refine ⟨B, R, zero, top, ord, ord.order, tb, tn, fun x xb => ?_⟩
  by_cases h : x = zero
  · exact (ord.read x top).mpr ⟨xb, tb, .inl h⟩
  obtain ⟨q, hq, vq⟩ := ord.unpack xb h
  exact (ord.below hq vq ht ok (weakest q)).2.2

end Erdos739.Prep
