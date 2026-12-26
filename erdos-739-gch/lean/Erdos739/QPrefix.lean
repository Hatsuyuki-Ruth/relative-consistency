module

public import Erdos739.QLength

@[expose] public section

/-! # Proper accumulation prefixes of a test -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}

/-- Accumulation in an ordinal gives an actual internal cofinal set. -/
theorem acc_cut (Z : M.Models ZF) (o : M.IsOrdinal η) (acc : Oc_acc_d U η) :
    ∃ V, (∀ x, M.mem x V ↔ M.mem x U ∧ M.mem x η) ∧ M.IsCofinalSubset V η := by
  obtainₛ V, read := ⟪x ∈ U | x ∈ η⟫
  refine ⟨V, read, acc.limit_l o, fun x hx => ((read x).mp hx).2, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨a, ae, xa, au⟩ := acc.2 x hx
    exact ⟨a, (read a).mpr ⟨au, ae⟩, xa⟩
  · rintro ⟨a, av, xa⟩
    exact o.transitive a ((read a).mp av).2 x xa

/-- Restrict a cofinal enumeration at the first index whose value is at
least η. At an accumulation point this yields a shorter cofinal enumeration
of precisely the required cut, even if the original enumeration jumps at η. -/
theorem cofinal_prefix (Z : M.Models ZF) {f κ}
    (seq : M.IsCofinalOrdinalSequence I f κ y) (ran : M.IsRangeOf I U f)
    (ey : M.mem η y) (acc : Oc_acc_d U η) :
    ∃ i, M.mem i κ ∧ ∃ V g, (∀ x, M.mem x V ↔ M.mem x U ∧ M.mem x η) ∧
      M.IsCofinalOrdinalSequence I g i η ∧ M.IsRangeOf I V g := by
  have k := ZF.modelsKP Z
  have ok := seq.isIncreasing.1.1.1
  have oe := seq.isLimitOrdinal.1.mem ey
  have fn := seq.isSetFunctionFromTo
  obtain ⟨V, cut, cv⟩ := acc_cut Z oe acc
  obtainₛ i, idx := ⟪j ∈ κ | ∃ x ∈ η, pairIn(j,x,f)⟫ using I
  have sub : M.MemberSubset i κ := fun j hj => ((idx j).mp hj).1
  have tr : M.TransitiveSet i := by
    intro j hj a aj
    obtain ⟨jk, x, xe, jx⟩ := (idx j).mp hj
    have ak := ok.transitive j jk a aj
    obtain ⟨v, _, av⟩ := fn.2.2 a ak
    exact (idx a).mpr ⟨ak, v, oe.transitive x xe v
      (seq.isIncreasing.2 a ak j jk aj v x av jx), av⟩
  have oi := KP.ordinal_of_transitive_l k tr fun j hj => ok.mem (sub j hj)
  have ik : M.mem i κ := by
    obtain ⟨v, vu, ev⟩ := ((seq.range_isCofinalSubset Z.1 ran).2.2 η).mp ey
    obtain ⟨j, jv⟩ := (ran v).mp vu
    have jk := fn.input_mem_of_pairMember jv
    have nj : ¬ M.mem j i := by
      intro ji
      obtain ⟨_, w, we, jw⟩ := (idx j).mp ji
      have eq := fn.1.2 j v w jv jw
      exact KP.mem_irrefl_d k η (oe.transitive w we η (eq ▸ ev))
    rcases KP.ordinal_trichotomy_l k oi ok with eq | lt | gt
    · exact (nj (eq.symm ▸ jk)).elim
    · exact lt
    · exact (nj (tr κ gt j jk)).elim
  obtainₛ g, gf, read := ⟪j ∈ i ↦ x ∈ V | pairIn(j,x,f)⟫ using I
  case total =>
    intro j hj
    obtain ⟨_, x, _, jx⟩ := (idx j).mp hj
    exact ⟨x, jx⟩
  case bound =>
    intro j x hj jx
    obtain ⟨_, a, ae, ja⟩ := (idx j).mp hj
    exact (cut x).mpr ⟨(ran x).mpr ⟨j,jx⟩, fn.1.2 j a x ja jx ▸ ae⟩
  have rg : M.IsRangeOf I V g := by
    intro x
    constructor
    · intro xv
      obtain ⟨xu, xe⟩ := (cut x).mp xv
      obtain ⟨j, jx⟩ := (ran x).mp xu
      exact ⟨j, (read j x).mpr ⟨(idx j).mpr ⟨fn.input_mem_of_pairMember jx, x, xe, jx⟩, jx⟩⟩
    · rintro ⟨_, h⟩
      exact gf.output_mem_of_pairMember h
  have ord : M.IsOrdinalValuedSequence I g i :=
    ⟨⟨oi, gf.1, gf.2.1⟩, fun _ _ _ h => oe.mem (cv.2.1 _ (gf.output_mem_of_pairMember h))⟩
  refine ⟨i, ik, V, g, cut, ⟨cv.1, ⟨ord, ?_⟩, ⟨oe, ord, V, rg, cv.2.2⟩,
    fun _ _ _ h => cv.2.1 _ (gf.output_mem_of_pairMember h)⟩, rg⟩
  exact fun a ha j hj aj x v ax jv => seq.isIncreasing.2 a (sub a ha) j (sub j hj)
    aj x v ((read a x).mp ax).2 ((read j v).mp jv).2

theorem countable_cofinality {Z : M.Models ZFC} {E i g}
    (params : Prep.Parameters (pairs Z) ω θ L E) (it : M.mem i θ)
    (seq : M.IsCofinalOrdinalSequence (pairs Z) g i η) (ran : M.IsRangeOf (pairs Z) V g) :
    M.IsCofinality (pairs Z) ω η := by
  have zf := ZFC.models_zf_l Z
  apply (ZF.cf_omega_countable_l (pairs Z) zf params.omega).mpr
  refine ⟨V, seq.range_isCofinalSubset Z.1 ran,
    Prep.compose_bound zf ?_ (params.initial_small it)⟩
  have fn := seq.isSetFunctionFromTo
  refine ZFC.surjection_bound_l (pairs Z) Z (F := g) ⟨fn.1, fn.2.1, ?_⟩ ?_
  · intro j hj
    obtain ⟨x, _, jx⟩ := fn.2.2 j hj
    exact ⟨x, (ran x).mpr ⟨j, jx⟩, jx⟩
  · intro x hx
    obtain ⟨j, jx⟩ := (ran x).mp hx
    exact ⟨j, fn.input_mem_of_pairMember jx, jx⟩

/-- All the tests meeting a limit cofinally give the same test there.
This is the boundary fact used in the limit steps of Lemma 3(i). -/
theorem State.Valid.limit_test (Z : M.Models ZF) (h : Valid I ω θ L p)
    (u : Test I p.graph p.records y U) (ey : M.mem η y) (acc : Oc_acc_d U η) :
    ∃ V, Row I p.records η V ∧ ∀ x, M.mem x V ↔ M.mem x U ∧ M.mem x η := by
  obtain ⟨_, co, _, pref⟩ := h.test Z u
  obtain ⟨V, cut, _⟩ := acc_cut Z (co.1.1.mem ey) acc
  obtain ⟨x, xe, xu⟩ := acc.1
  exact ⟨V, ⟨⟨x, (pref η ey acc x).mpr ⟨xu,xe⟩⟩,
    fun a => (cut a).trans (pref η ey acc a).symm⟩, cut⟩

end Erdos739.Q
