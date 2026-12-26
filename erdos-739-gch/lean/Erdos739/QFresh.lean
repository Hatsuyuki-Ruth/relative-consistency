module

public import Erdos739.QPrefix
public import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence

@[expose] public section

/-!
# A new ladder above any bound

Choose the first y above b with cofinality θ. This characterizes the
endpoint b + θ without needing to compute ordinal addition. Thin the
successors above b to a cofinal sequence in y of length θ.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}

structure Fresh (I : 𝒞.Interpretation M) (θ L ρ b y U : M.Domain) : Prop where
  high : M.mem ρ b
  below : M.mem b y
  bound : M.mem y L
  cf : M.IsCofinality I θ y
  first : ∀ δ, M.mem δ y → M.IsCofinality I θ δ → ¬ M.mem b δ
  enumeration : ∃ f, M.IsCofinalOrdinalSequence I f θ y ∧ M.IsRangeOf I U f
  points : ∀ x, M.mem x U → M.mem b x ∧ ∃ a, M.SuccessorOf x a

theorem successor_tail (Z : M.Models ZF) (lim : M.IsLimitOrdinal y) (by' : M.mem b y) :
    ∃ S, M.IsCofinalSubset S y ∧ ∀ x, M.mem x S → M.mem b x ∧ ∃ a, M.SuccessorOf x a := by
  obtainₛ S, read := ⟪x ∈ y | b ∈ x ∧ ∃ a, Formula.satisfies_isSuccessor_iff(x,a)⟫
  refine ⟨S, ⟨lim, fun x hx => ((read x).mp hx).1, fun x => ?_⟩,
    fun x hx => ((read x).mp hx).2⟩
  constructor
  · intro xy
    obtain ⟨a, ay, ba, xa⟩ := larger Z lim by' xy
    obtain ⟨s, hs⟩ := KP.exists_successor (ZF.modelsKP Z) a
    exact ⟨s, (read s).mpr ⟨succ_lt Z lim ay hs, (hs b).mpr (.inl ba), a, hs⟩,
      (hs x).mpr (.inl xa)⟩
  · rintro ⟨v, vs, xv⟩
    exact lim.1.transitive v ((read v).mp vs).1 x xv

theorem fresh_exists {Z : M.Models ZFC} {E}
    (params : Prep.Parameters (pairs Z) ω θ L E) (rl : M.mem ρ L) (xl : M.mem x L) :
    ∃ b y U, M.mem x b ∧ Fresh (pairs Z) θ L ρ b y U := by
  have zf := ZFC.models_zf_l Z
  have k := ZF.modelsKP zf
  let I := pairs Z
  have lim := length_limit params
  obtain ⟨b, bl, rb, xb⟩ := larger zf lim rl xl
  obtain ⟨C, club, read⟩ := oc_tail_club_l k lim bl
  obtain ⟨v, vc, cf⟩ := oc_club_cf_member_l I Z params.regular.2 params.regular.1
    (mem_hartogs zf params.theta.1 params.lambda) club
  obtainₛ A, spec := ⟪a ∈ C | isCof(θ,a)⟫ using I
  obtain ⟨y, hy, least⟩ := KP.mem_minimal_exists_d k
    (show ∃ a, M.mem a A from ⟨v, (spec v).mpr ⟨vc,cf⟩⟩)
  obtain ⟨yc, cy⟩ := (spec y).mp hy
  obtain ⟨yl, by'⟩ := (read y).mp yc
  obtain ⟨_, sy⟩ := cy.2.1
  obtain ⟨S, cs, pts⟩ := successor_tail zf sy.isLimitOrdinal by'
  obtain ⟨f, seq, vals⟩ := ZF.cofinal_subset_sequence_l I zf cy cs
  obtain ⟨U, ran, _⟩ := seq.isLimit.2.2
  refine ⟨b, y, U, xb, rb, by', yl, cy, ?_, ⟨f,seq,ran⟩, ?_⟩
  · intro δ dy cd bd
    exact least δ ((spec δ).mpr ⟨(read δ).mpr ⟨lim.1.transitive y yl δ dy,bd⟩,cd⟩) dy
  · intro a au
    obtain ⟨i, ia⟩ := (ran a).mp au
    exact pts a (vals i a ia)

namespace Fresh
variable (d : Fresh I θ L ρ b y U)
include d

theorem cofinal (Z : M.Models ZF) : M.IsCofinalSubset U y := by
  obtain ⟨_, seq, ran⟩ := d.enumeration
  exact seq.range_isCofinalSubset Z.1 ran

theorem old (Z : M.Models ZF) : M.mem ρ y :=
  (d.cofinal Z).1.1.transitive b d.below ρ d.high

theorem above (Z : M.Models ZF) (xu : M.mem x U) : M.mem ρ x :=
  ((d.cofinal Z).1.1.mem ((d.cofinal Z).2.1 x xu)).transitive b (d.points x xu).1 ρ d.high

theorem acc_above (Z : M.Models ZF) (ey : M.mem η y) (acc : Oc_acc_d U η) : M.mem b η := by
  obtain ⟨a, ae, au⟩ := acc.1
  exact ((d.cofinal Z).1.1.mem ey).transitive a ae b (d.points a au).1

theorem new_acc (Z : M.Models ZF) (ey : M.mem η y) (acc : Oc_acc_d U η) : ¬ M.mem η ρ := by
  have oe := (d.cofinal Z).1.1.mem ey
  have re := oe.transitive b (d.acc_above Z ey acc) ρ d.high
  exact fun er => KP.mem_irrefl_d (ZF.modelsKP Z) η (oe.transitive ρ re η er)

end Fresh
end Erdos739.Q
