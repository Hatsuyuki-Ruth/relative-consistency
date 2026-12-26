-- Modified for relative-consistency: ported to the Lean module system.
module

public import YesMetaZFC.SetTheory.Filter.Relative
public import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
public import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

@[expose] public section

/-! # 滤子族的内部可数交性质

只要求每个内部 ω 族有共同成员，不附加任意 κ 短交封闭或选择公理。
-/
namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Cc_d / cc_m (ω D U) in M :=
  ⟪∀ F, fn0_sat_l(ω, U, F) → ∃ v ∈ D,  ∀ n B, n ∈ ω → rd_entry_sat_l(n, B, F) → v ∈ B⟫

end YesMetaZFC.SetTheory.FilterZF
