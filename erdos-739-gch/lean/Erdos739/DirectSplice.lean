module

public import Erdos739.DirectColumns

@[expose] public section

/-!
# Lemma 4. The table part of the exact lift

Given the stronger graph and the chosen columns below β, retain exactly
those columns there. Extend the original columns at all other indices.
The only obligations of (4) above the cut already occurred in the old
tables. The forcing decisions themselves are a separate stage argument.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
open Erdos739.Q
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E α β γ K J T W A D f g x y ξ : M.Domain} {p q : Q.State M}

section
variable (H : 𝒞.Interpretation M)

set_predicate PreservesBelow / preservesBelow_m[𝒞] (α β T W) in M using H :=
  ⟪∀ ξ ∈ β, ∀ f, pairIn(ξ,f,T) → ∃ g, pairIn(ξ,g,W) ∧ Formula.satisfies_isRestriction_iff(f,g,α)⟫

set_predicate InheritedAbove / inheritedAbove_m[𝒞] (β A T W) in M using H :=
  ⟪∀ ξ g, ¬ ξ ∈ β → pairIn(ξ,g,W) → ∀ x y, pairIn(x,y,A) → SameValue(g,x,y) →
    ∃ f, pairIn(ξ,f,T) ∧ SameValue(f,x,y)⟫

end

/-- The exact splice is an operation on sets inside the model, including
when the two supports overlap. -/
theorem splice (zf : M.Models ZF) {U V}
    (old : Family I ω E α D K T)
    (low : Family I ω E γ A J W) (sub : M.MemberSubset J β)
    (above : Family I ω E γ A K V) (both : M.IsUnionOfTwo U K J)
    (below : PreservesBelow I α β T W) :
    ∃ H, Family I ω E γ A U H ∧ M.IsRestrictionOf I W H β ∧
      ∀ i, ¬ M.mem i β → ∀ g, M.PairMember I i g H ↔ M.PairMember I i g V := by
  obtainₛ Y, _im, H, fn, read := ⟪i ∈ U ↦ g | (i ∈ β ∧ pairIn(i,g,W)) ∨
    (¬ i ∈ β ∧ pairIn(i,g,V))⟫ using I
  case total =>
    intro i iu
    by_cases ib : M.mem i β
    · have ij : M.mem i J := by
        rcases (both i).mp iu with ik | ij
        · obtain ⟨f,hf⟩ := (old.2.1 i).mp ik
          obtain ⟨g,ig,_⟩ := below i ib f hf
          exact (low.2.1 i).mpr ⟨g,ig⟩
        · exact ij
      obtain ⟨g,ig⟩ := (low.2.1 i).mp ij
      exact ⟨g,.inl ⟨ib,ig⟩⟩
    · have ik := ((both i).mp iu).resolve_right (fun ij => ib (sub i ij))
      obtain ⟨g,ig⟩ := (above.2.1 i).mp ik
      exact ⟨g,.inr ⟨ib,ig⟩⟩
  case unique =>
    intro i _ f g a b
    rcases a with ⟨ib,hf⟩ | ⟨ib,hf⟩ <;> rcases b with ⟨jb,hg⟩ | ⟨jb,hg⟩
    · exact low.1.2 i f g hf hg
    · exact (jb ib).elim
    · exact (ib jb).elim
    · exact above.1.2 i f g hf hg
  refine ⟨H,⟨fn.1,fn.2.1,?_⟩,⟨low.1.1,?_⟩,?_⟩
  · intro i g ig
    exact ((read i g).mp ig).2.elim (fun h => low.2.2 i g h.2) (fun h => above.2.2 i g h.2)
  · intro i g
    constructor
    · intro ig
      have ij := (low.2.1 i).mpr ⟨g,ig⟩
      exact ⟨sub i ij,(read i g).mpr ⟨(both i).mpr (.inr ij),.inl ⟨sub i ij,ig⟩⟩⟩
    · rintro ⟨ib,ig⟩
      exact (((read i g).mp ig).2.resolve_right fun h => h.1 ib).2
  · intro i ib g
    refine ⟨fun ig => (((read i g).mp ig).2.resolve_left fun h => ib h.1).2,fun ig => ?_⟩
    exact (read i g).mpr ⟨(both i).mpr (.inl ((above.2.1 i).mpr ⟨g,ig⟩)),.inr ⟨ib,ig⟩⟩

/-- Exact lifting of all the support, colouring and omission requirements
of Section 4. Above β no new same-colour edge needs to be decided. -/
theorem lift_tables {Z : M.Models ZFC} (params : Prep.Parameters (pairs Z) ω θ L E)
    (h : p.Valid (pairs Z) ω θ L) (h' : q.Valid (pairs Z) ω θ L)
    (le : q.Extends (pairs Z) p) (old : Family (pairs Z) ω E p.length p.records K T)
    (low : Family (pairs Z) ω E q.length q.records J W) (sub : M.MemberSubset J β)
    (below : PreservesBelow (pairs Z) p.length β T W)
    (ks : M.CardinalLessOrEqual (pairs Z) K θ) (js : M.CardinalLessOrEqual (pairs Z) J θ) :
    ∃ U H, M.IsUnionOfTwo U K J ∧ M.CardinalLessOrEqual (pairs Z) U θ ∧
      Family (pairs Z) ω E q.length q.records U H ∧ M.IsRestrictionOf (pairs Z) W H β ∧
      Preserves (pairs Z) p.length T H ∧ InheritedAbove (pairs Z) β q.graph T H := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨V,above,keep,inherited⟩ := extend_family params h h' le old (J := K) (fun _ => id)
  obtainₛ U, both := ⟪K ∪ J⟫
  have us := ZF.infinite_union_two_l (pairs Z) zf params.omega params.infinite ks js both
  obtain ⟨H,family,rest,high⟩ := splice zf old low sub above both below
  refine ⟨U,H,both,us,family,rest,?_,?_⟩
  · intro i f hf
    by_cases ib : M.mem i β
    · obtain ⟨g,ig,fg⟩ := below i ib f hf
      exact ⟨g,((rest.2 i g).mp ig).2,fg⟩
    · obtain ⟨g,ig,fg⟩ := keep i f hf
      exact ⟨g,(high i ib g).mpr ig,fg⟩
  · exact fun i g ib ig => inherited i g ((high i ib g).mp ig)

end Erdos739.Direct
