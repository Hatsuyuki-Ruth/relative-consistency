module

public import Erdos739.PrepCardinals
public import YesMetaZFC.SetTheory.Card.PowerBound
public import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
public import YesMetaZFC.SetTheory.Card.SmallBound
public import YesMetaZFC.SetTheory.Ideal.ClubNormal
public import YesMetaZFC.SetTheory.Ideal.ClubIntersection

@[expose] public section

/-! # Size bounds for the thinning argument -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

variable {ω θ L E : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (ch : ∀ P, M.IsPowerSetOf P ω → M.CardinalLessOrEqual (pairs Z) P θ)

theorem compose_bound {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    (zf : M.Models ZF) {X Y T} (h : M.CardinalLessOrEqual I X Y)
    (k : M.CardinalLessOrEqual I Y T) : M.CardinalLessOrEqual I X T := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ZF.exists_compositionInjection zf I hf hg

theorem restrict_bound {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    (zf : M.Models ZF) {X Y T} (sub : M.MemberSubset X Y)
    (h : M.CardinalLessOrEqual I Y T) : M.CardinalLessOrEqual I X T :=
  compose_bound zf (ZF.exists_inclusionInjection zf I sub) h

theorem strict_bound {cf κ Y μ : M.Domain} (cof : M.IsCofinality (pairs Z) cf κ)
    (sub : M.MemberSubset Y κ) (lt : M.mem μ cf) (small : M.CardinalLessOrEqual (pairs Z) Y μ) :
    ∃ h, M.mem h κ ∧ M.MemberSubset Y h := by
  obtain ⟨b,hb,bound⟩ := (ZF.small_subset_bounded_l (pairs Z) (ZFC.models_zf_l Z) cof
    sub lt small).exists_bound
  obtain ⟨_,seq⟩ := cof.2.1
  obtain ⟨c,hc,bc⟩ := seq.isLimitOrdinal.2.2 b hb
  refine ⟨c,hc,fun v hv => ?_⟩
  rcases bound v hv with eq | vb
  · exact eq.symm ▸ bc
  · exact (seq.isLimitOrdinal.1.mem hc).transitive b bc v vb

/-- If 2^μ = θ = μ⁺, the subsets of size at most μ of a set of size
at most θ form a family of size at most θ. This is used at both
successors. -/
theorem small_subsets {μ X} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (pairs Z) ω θ)
    (hart : M.IsHartogsNumber (pairs Z) θ μ) (reg : M.IsRegularCardinal (pairs Z) θ)
    (lt : M.mem μ θ)
    (ch : ∀ P, M.IsPowerSetOf P μ → M.CardinalLessOrEqual (pairs Z) P θ)
    (hx : M.CardinalLessOrEqual (pairs Z) X θ) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) U θ ∧
      ∀ s, M.MemberSubset s X → M.CardinalLessOrEqual (pairs Z) s μ → M.mem s U := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨f,hf⟩ := hx
  obtain ⟨P,hP⟩ := ZF.exists_powerSet zf μ
  obtainₛ A, im, g, fn, gr := ⟪i ∈ θ ↦ Y | ∃ S, (∀ x, x ∈ S ↔ x ∈ X ∧
    ∃ j ∈ i, pairIn(x,j,f)) ∧ Formula.satisfies_isPowerSet_iff(Y,S)⟫ using I
  case total =>
    intro i _
    obtainₛ S, hs := ⟪x ∈ X | ∃ j ∈ i, pairIn(x,j,f)⟫ using I
    obtain ⟨Y,hY⟩ := ZF.exists_powerSet zf S
    exact ⟨Y,S,hs,hY⟩
  case unique =>
    rintro i _ Y W ⟨S,hs,hy⟩ ⟨T,ht,hw⟩
    have eq := Z.1.eq_of_same_members S T fun x => (hs x).trans (ht x).symm
    subst T
    exact Structure.IsPowerSetOf.eq Z.1 hy hw
  have small := ZFC.surjection_bound_l I Z fn (by
    intro Y hY
    obtain ⟨i,hi,hs⟩ := (im Y).mp hY
    exact ⟨i,hi,(gr i Y).mpr ⟨hi,hs⟩⟩)
  obtainₛ U, un := ⟪⋃ A⟫
  refine ⟨U, ZFC.infinite_union_l I Z hw inf small un ?_, ?_⟩
  · intro Y hY
    obtain ⟨i,hi,S,hs,hy⟩ := (im Y).mp hY
    obtainₛ r, rn, read := ⟪x ∈ S ↦ j ∈ i | pairIn(x,j,f)⟫ using I
    case total =>
      intro x hx
      obtain ⟨j,_,xj⟩ := ((hs x).mp hx).2
      exact ⟨j,xj⟩
    case bound =>
      intro x j hx xj
      obtain ⟨k,ki,xk⟩ := ((hs x).mp hx).2
      exact hf.1.1.2 x k j xk xj ▸ ki
    have si : M.CardinalLessOrEqual I S i :=
      ⟨r,rn,fun x y j xj yj => hf.2 x y j ((read x j).mp xj).2 ((read y j).mp yj).2⟩
    obtain ⟨k,hk⟩ := compose_bound zf si ((hart.2 _ (hart.1.mem hi)).mp hi)
    exact compose_bound zf (ZF.power_injection_l I zf hy hP hk) (ch P hP)
  · intro s sub count
    obtainₛ R, image, m, map, read := ⟪x ∈ s ↦ j | pairIn(x,j,f)⟫ using I
    case total =>
      intro x hx
      obtain ⟨j,_,xj⟩ := hf.1.2.2 x (sub x hx)
      exact ⟨j,xj⟩
    have rs := ZFC.surjection_bound_l I Z map (by
      intro j hj
      obtain ⟨x,hx,xj⟩ := (image j).mp hj
      exact ⟨x,hx,(read x j).mpr ⟨hx,xj⟩⟩)
    have rt : M.MemberSubset R θ := by
      intro j hj
      obtain ⟨_,_,xj⟩ := (image j).mp hj
      exact hf.1.output_mem_of_pairMember xj
    obtain ⟨i,hi,ri⟩ := strict_bound reg rt lt (compose_bound zf rs count)
    obtain ⟨Y,hY,iy⟩ := fn.2.2 i hi
    obtain ⟨_,S,hs,hy⟩ := (gr i Y).mp iy
    refine (un s).mpr ⟨Y,hY,(hy s).mpr (fun x hx => (hs x).mpr ⟨sub x hx,?_⟩)⟩
    obtain ⟨j,hj,xj⟩ := map.2.2 x hx
    exact ⟨j,ri j hj,((read x j).mp xj).2⟩

include params

theorem Parameters.infinite : M.IsInfiniteCardinal (pairs Z) ω θ := by
  have zf := ZFC.models_zf_l Z
  exact ⟨params.theta.isCardinal zf _, ZF.exists_inclusionInjection zf _
    (params.theta.1.transitive _ (params.omega_lt zf))⟩

theorem Parameters.regular :
    M.IsRegularCardinal (pairs Z) θ ∧ M.IsRegularCardinal (pairs Z) L := by
  have zf := ZFC.models_zf_l Z
  have inf : M.IsInfiniteCardinal (pairs Z) ω ω :=
    ⟨ZF.omega_cardinal_l (pairs Z) zf params.omega,
      ZF.exists_inclusionInjection zf _ (fun _ => id)⟩
  exact ⟨ZFC.hartogs_regular_l (pairs Z) Z params.omega inf params.theta,
    ZFC.hartogs_regular_l (pairs Z) Z params.omega params.infinite params.lambda⟩

theorem Parameters.product {X Y P} (h : M.IsCartesianProduct (pairs Z) P X Y)
    (hx : M.CardinalLessOrEqual (pairs Z) X θ) (hy : M.CardinalLessOrEqual (pairs Z) Y θ) :
    M.CardinalLessOrEqual (pairs Z) P θ :=
  ZF.infinite_product_l (pairs Z) (ZFC.models_zf_l Z) params.omega params.infinite hx hy h

include ch

/-- Under CH every set X of size at most θ has a family of size at most θ
containing all its countable subsets. Take the union of the power sets
of the countable initial segments of an injection into θ. -/
theorem countable_subsets {X} (hx : M.CardinalLessOrEqual (pairs Z) X θ) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) U θ ∧
      ∀ s, M.MemberSubset s X → M.CardinalLessOrEqual (pairs Z) s ω → M.mem s U :=
  small_subsets params.omega params.infinite params.theta params.regular.1
    (params.omega_lt (ZFC.models_zf_l Z)) ch hx

end Erdos739.Prep
