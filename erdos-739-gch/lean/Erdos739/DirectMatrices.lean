module

public import Erdos739.DirectAntichains
public import Erdos739.DirectGCH

@[expose] public section

/-!
# The antichain tables used in §4

A row is a function from a maximal antichain to θ. A table lists a row
for each vertex in λ. Count these internal codes, and locate all rows
simultaneously at one earlier stage, retaining maximality.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ A C S F D δ : M.Domain}

def Matrix (Z : M.Models ZFC) (d : Setup M) (B R F : M.Domain) : Prop :=
  M.IsSequenceOfLength (pairs Z) F d.L ∧
    ∀ i f, Entry_d M i f F → ∃ A, Max_antichain_d M B R d.z A ∧
      M.IsSetFunctionFromTo (pairs Z) f A d.θ

set_predicate Fits / fits_m (H f δ) in M :=
  ⟪∃ C S, AtStage(H,δ,C,S) ∧ ∀ x k, entry_sat_l(x,k,f) → x ∈ C⟫

variable (ok : d.Valid Z) (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
  (tower : Tower Z d Λ H) (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

include ok hart gch

/-- The counting argument also works with an ambient set X containing
many carriers. Maximality and the chain condition refer to the actual
order on B, so no compatibility assertion for X is needed. -/
theorem matrix_pool {X} (bound : M.CardinalLessOrEqual (pairs Z) X Λ) :
    ∃ V, M.CardinalLessOrEqual (pairs Z) V Λ ∧
      ∀ B R, M.MemberSubset B X → Ccc_d M (pairs Z) d.L B R d.z →
        ∀ F, Matrix Z d B R F → M.mem F V := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have h := ok.params
  obtain ⟨lt,inf,_⟩ := successor_sizes ok hart
  have tl := mem_hartogs zf h.theta.1 h.lambda
  have th := ZF.exists_inclusionInjection zf I
    (hart.1.transitive _ (hart.1.transitive _ lt _ tl))
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct zf I X d.θ
  have size := ZF.infinite_product_l I zf h.omega inf bound th prod
  obtain ⟨U,us,pool⟩ := large_families ok gch hart size
  obtain ⟨V,space⟩ := ZF.exists_functionSpace zf I d.L U
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet zf d.L
  have vq := Prep.name_count_of_hartogs gch h.omega h.second_infinite hart h.second_infinite
    (fun _ => id) pow us space
  obtain ⟨j,bij⟩ := Prep.ground_gch Z gch d.ω d.L Q Λ h.omega h.second_infinite pow hart
  refine ⟨V,Prep.compose_bound zf vq ⟨j,bij.1⟩,fun _ _ sub cc F mat => (space F).mpr
    ⟨mat.1.2.1,mat.1.2.2,fun i il => ?_⟩⟩
  obtain ⟨f,hf⟩ := (mat.1.2.2 i).mp il
  obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
  have small := Prep.compose_bound zf (Prep.function_bound fn.1
    (fun _ _ => fn.input_mem_of_pairMember)) (cc A maxA.1)
  refine ⟨f,pool f ?_ small,hf⟩
  intro t tf
  obtain ⟨x,k,pair⟩ := fn.1.1 t tf
  have xk : Entry_d M x k f := ⟨t,pair,tf⟩
  exact (prod t).mpr ⟨x,sub x (maxA.1.1 x (fn.input_mem_of_pairMember xk)).1,
    k,fn.output_mem_of_pairMember xk,pair⟩

include tower

/-- One pool with at most Λ elements contains every valid table at
this stage, including the final stage. -/
theorem matrix_bound (slot : AtStage H α B R) :
    ∃ V, M.CardinalLessOrEqual (pairs Z) V Λ ∧
      ∀ F, Matrix Z d B R F → M.mem F V := by
  obtain ⟨V,size,all⟩ := matrix_pool ok hart gch (tower.size ok hart gch slot)
  exact ⟨V,size,all B R (fun _ => id) (tower.chain_condition ok hart gch slot)⟩

/-- Choose the least stage bound for each row by Replacement. The
range has size at most λ and so is bounded in regular Λ. -/
theorem Matrix.bounded (slot : AtStage H Λ B R) (mat : Matrix Z d B R F) :
    ∃ δ C S, M.mem δ Λ ∧ AtStage H δ C S ∧
      ∀ i f, Entry_d M i f F → ∀ x k, Entry_d M x k f → M.mem x C := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have O := tower.sound slot
  obtainₛ Y, im, g, fn, gr := ⟪i ∈ d.L ↦ h | h ∈ Λ ∧ ∃ f, entry_sat_l(i,f,F) ∧
    Fits(H,f,h) ∧ ∀ a ∈ h, ¬ Fits(H,f,a)⟫ using I
  case total =>
    intro i il
    obtain ⟨f,hf⟩ := (mat.1.2.2 i).mp il
    obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
    obtain ⟨δ,C,S,dl,place,sub⟩ := O.antichain_bounded ok hart tower gch maxA.1
    have fit : Fits H f δ := ⟨C,S,place,fun x _ xk => sub x (fn.input_mem_of_pairMember xk)⟩
    obtainₛ X, spec := ⟪a ∈ Λ | Fits(H,f,a)⟫
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ a, M.mem a X from ⟨δ,(spec δ).mpr ⟨dl,fit⟩⟩)
    obtain ⟨vl,good⟩ := (spec v).mp hv
    exact ⟨v,vl,f,hf,good,fun a av ha => least a
      ((spec a).mpr ⟨hart.1.transitive _ vl a av,ha⟩) av⟩
  case unique =>
    rintro i _ a v ⟨al,f,hf,ha,ma⟩ ⟨vl,g,hg,hv,mv⟩
    have e := mat.1.2.1.2 i f g hf hg
    subst g
    rcases hart.1.compare_eq_l Z.1 al vl with eq | av | va
    · exact eq
    · exact (mv a av ha).elim
    · exact (ma v va hv).elim
  have small := ZFC.surjection_bound_l I Z fn (by
    intro a ha
    obtain ⟨i,il,h⟩ := (im a).mp ha
    exact ⟨i,il,(gr i a).mpr ⟨il,h⟩⟩)
  have yl : M.MemberSubset Y Λ := by
    intro a ha
    obtain ⟨_,_,al,_⟩ := (im a).mp ha
    exact al
  obtain ⟨lt,_,reg⟩ := successor_sizes ok hart
  obtain ⟨δ,dl,bound⟩ := Prep.strict_bound reg yl lt small
  obtain ⟨C,S,place,P⟩ := tower.has δ (.inr dl)
  refine ⟨δ,C,S,dl,place,?_⟩
  intro i f hf x k xk
  obtain ⟨a,ay,ia⟩ := fn.2.2 i ((mat.1.2.2 i).mpr ⟨f,hf⟩)
  obtain ⟨_,_,g,hg,⟨D,U,early,fit⟩,_⟩ := (gr i a).mp ia
  have e := mat.1.2.1.2 i f g hf hg
  subst g
  exact P.inclusion (tower.sound early) ((hart.1.mem dl).transitive a (bound a ay)) x
    (fit x k xk)

/-- The same table, with the same conditions and answers, is a table
of maximal antichains in a single earlier order. -/
theorem Matrix.earlier (slot : AtStage H Λ B R) (mat : Matrix Z d B R F)
    (base : Base Z d) : ∃ δ C S, M.mem δ Λ ∧ AtStage H δ C S ∧ Matrix Z d C S F := by
  obtain ⟨δ,C,S,dl,place,fit⟩ := mat.bounded ok hart tower gch slot
  obtain ⟨π,res⟩ := (tower.sound slot).restriction (tower.sound place) base
    (hart.1.mem dl) (hart.1.transitive _ dl)
  refine ⟨δ,C,S,dl,place,mat.1,fun i f hf => ?_⟩
  obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
  refine ⟨A,(res.maximal_iff ?_).mp maxA,fn⟩
  intro x xa
  obtain ⟨k,_,xk⟩ := fn.2.2 x xa
  exact fit i f hf x k xk

end Erdos739.Direct
