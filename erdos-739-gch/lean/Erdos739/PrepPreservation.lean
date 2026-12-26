module

public import Erdos739.PrepClosed
public import Erdos739.Transfer
public import YesMetaZFC.Model.Forcing.Closed.Extension
public import YesMetaZFC.Model.Forcing.Ground.TreeShift

@[expose] public section

/-! # Consequences of countable closure for the preparation extension -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing
variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop}
  (r : Run M B R z G) (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (params : Parameters (pairs r.zfc) ω θ L E)

/-- The check map in the preservation theorem is the one used to read
both generic tables. The hypotheses here do not include CH. -/
structure Preserved (r : Run M B R z G) (ω θ : M.Domain) : Prop where
  omegaOne : r.N.IsHartogsNumber (pairs r.extZ) (r.j θ) (r.j ω)
  reals : ∀ x, r.N.MemberSubset x (r.j ω) → ∃ a, M.MemberSubset a ω ∧ r.j a = x
  sequences : ∀ X F, r.N.IsSetFunctionFromTo (pairs r.extZ) F (r.j ω) (r.j X) →
    ∃ g, M.IsSetFunctionFromTo (pairs r.zfc) g ω X ∧ r.j g = F
  subsets : ∀ X Y, r.N.MemberSubset Y (r.j X) →
    r.N.CardinalLessOrEqual (pairs r.extZ) Y (r.j ω) →
    ∃ A, M.MemberSubset A X ∧ M.CardinalLessOrEqual (pairs r.zfc) A ω ∧ r.j A = Y
  countable : ∀ X, r.N.CardinalLessOrEqual (pairs r.extZ) (r.j X) (r.j ω) ↔
    M.CardinalLessOrEqual (pairs r.zfc) X ω

include O params

theorem preservation : Preserved r ω θ := by
  obtain ⟨_, e, checks, _, _, _, reals, seq, sub, count, one, _⟩ :=
    closed_extension_l O.order r.zfc r.gen params.omega (O.closed params) r.accepted
  have eq : e = r.j := funext fun a =>
    (gval_check_map_l O.order (ZFC.models_zf_l r.zfc) r.gen r.accepted e checks a _).mp (r.ground a)
  subst e
  exact ⟨one θ params.theta, reals, seq, sub, count⟩

/-- Closure identifies the first successor in the preparation sentence. For the
second, we still need to show that λ remains a cardinal. -/
theorem extension_parameters (card : r.N.IsCardinal (pairs r.extZ) (r.j L)) :
    Parameters (pairs r.extZ) (r.j ω) (r.j θ) (r.j L) (r.j E) := by
  refine ⟨r.omega params.omega, (preservation r O params).omegaOne,
    r.hartogs params.theta.1 params.lambda card, ?_⟩
  have even n := image_even_l (n := n) (ZFC.models_zf_l r.zfc) (ZFC.models_zf_l r.extZ)
    r.j r.inj r.full params.omega
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn, rfl⟩ := (r.full E y).mp hy
    have old := (params.even n).mp hn
    exact ⟨r.mem.mpr old.1, (even n).mp old.2⟩
  · rintro ⟨hw, h⟩
    obtain ⟨n, hn, rfl⟩ := (r.full ω y).mp hw
    exact r.mem.mpr ((params.even n).mpr ⟨hn, (even n).mpr h⟩)

end Erdos739.Prep
