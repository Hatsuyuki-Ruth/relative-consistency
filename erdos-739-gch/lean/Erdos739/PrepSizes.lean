module

public import Erdos739.PrepPattern

@[expose] public section

/-! # Countability of the components of a pattern -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

variable {ω θ L E : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (ch : ∀ P, M.IsPowerSetOf P ω → M.CardinalLessOrEqual (pairs Z) P θ)
variable {P Q F A X Y W R d l D i : M.Domain}

include params

theorem Parameters.initial_small (hd : M.mem d θ) :
    M.CardinalLessOrEqual (pairs Z) d ω :=
  (params.theta.2 d (params.theta.1.mem hd)).mp hd

theorem Parameters.even_sub : M.MemberSubset E θ := by
  have wt := params.omega_lt (ZFC.models_zf_l Z)
  exact fun n hn => params.theta.1.transitive ω wt n ((params.even n).mp hn).1

theorem Parameters.rectangle_small (hd : M.mem d θ) (ha : M.CardinalLessOrEqual (pairs Z) A ω)
    (rect : Rectangle d A F E) : M.CardinalLessOrEqual (pairs Z) F ω := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have es : M.CardinalLessOrEqual I E ω :=
    ZF.exists_inclusionInjection zf I (fun n hn => ((params.even n).mp hn).1)
  obtain ⟨U,hu⟩ := ZF.exists_cartesianProduct zf I d E
  obtain ⟨V,hv⟩ := ZF.exists_cartesianProduct zf I A U
  have us := ZF.countable_product_l I zf params.omega (params.initial_small hd) es hu
  apply restrict_bound zf _ (ZF.countable_product_l I zf params.omega ha us hv)
  intro t ht
  obtain ⟨a,xa,j,hj,c,hc,v,tv,vc⟩ := rect.1 t ht
  exact (hv t).mpr ⟨a,xa,v,(hu v).mpr ⟨j,hj,c,hc,vc⟩,tv⟩

theorem Parameters.guesses_small (hl : M.mem l θ) (tri : Guesses l D) :
    M.CardinalLessOrEqual (pairs Z) D ω := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have ls := params.initial_small hl
  obtain ⟨U,hu⟩ := ZF.exists_cartesianProduct zf I l l
  obtain ⟨V,hv⟩ := ZF.exists_cartesianProduct zf I l U
  have us := ZF.countable_product_l I zf params.omega ls ls hu
  apply restrict_bound zf _ (ZF.countable_product_l I zf params.omega ls us hv)
  intro t ht
  obtain ⟨a,xa,j,hj,c,hc,v,tv,vc⟩ := tri.1 t ht
  have sub := (params.theta.1.mem hl).transitive a xa
  exact (hv t).mpr ⟨a,xa,v,(hu v).mpr ⟨j,sub j hj,c,sub c hc,vc⟩,tv⟩

omit params in
/-- The first projection injects a single-valued relation into any set
containing its domain. This applies to both the preparation and the direct orders. -/
theorem function_bound (fn : M.IsSetFunction (pairs Z) F)
    (sub : ∀ j c, Entry_d M j c F → M.mem j d) : M.CardinalLessOrEqual (pairs Z) F d := by
  have zf := ZFC.models_zf_l Z
  obtainₛ f, hf, read := ⟪t ∈ F ↦ j ∈ d | ∃ c, kpair0_sat_l(t,j,c)⟫ using (pairs Z)
  case total => exact fun t ht => fn.1 t ht
  case unique =>
    rintro t _ j k ⟨c,tc⟩ ⟨v,tv⟩
    exact (kpair_injective_l M tc tv).1
  case bound =>
    rintro t j ht ⟨c,tc⟩
    exact sub j c ⟨t,tc,ht⟩
  refine ⟨f,hf,?_⟩
  intro s t j sj tj
  obtain ⟨hs,c,sc⟩ := (read s j).mp sj
  obtain ⟨ht,v,tv⟩ := (read t j).mp tj
  have eq := fn.2 j c v ⟨s,sc,hs⟩ ⟨t,tv,ht⟩
  subst v
  exact kpair_unique_l M Z.1 sc tv

theorem Parameters.graph_small (square : M.IsCartesianProduct (pairs Z) P θ θ)
    (hd : M.mem d θ) (sub : M.MemberSubset Y θ)
    (fn : M.IsSetFunctionFromTo (pairs Z) F d Y) :
    M.MemberSubset F P ∧ M.CardinalLessOrEqual (pairs Z) F ω := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨j,c,tc⟩ := fn.1.1 t ht
    have jc : M.PairMember I j c F := ⟨t,tc,ht⟩
    exact (square t).mpr ⟨j,params.theta.1.transitive _ hd j (fn.input_mem_of_pairMember jc),
      c,sub c (fn.output_mem_of_pairMember jc),tc⟩
  · exact compose_bound zf (function_bound fn.1 (fun _ _ => fn.input_mem_of_pairMember))
      (params.initial_small hd)

omit params in
theorem row_set_small
    (rect : Rectangle d A F E) (ha : M.CardinalLessOrEqual (pairs Z) A ω)
    (rows : WholeRows (pairs Z) R A F d E) : M.CardinalLessOrEqual (pairs Z) R ω := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨V,hv,f,fn,onto⟩ := row_family zf (pairs Z) rect
  have eq := Z.1.eq_of_same_members R V (fun x => (rows x).trans (hv x).symm)
  subst V
  exact compose_bound zf (ZFC.surjection_bound_l (pairs Z) Z fn onto) ha

omit params in
/-- Cartesian products and triples with one bound on all factors. -/
theorem bounded_triples (hw0 : M.IsOmega ω) (inf : M.IsInfiniteCardinal (pairs Z) ω θ) {X Y W}
    (hx : M.CardinalLessOrEqual (pairs Z) X θ) (hy : M.CardinalLessOrEqual (pairs Z) Y θ)
    (hw : M.CardinalLessOrEqual (pairs Z) W θ) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) U θ ∧
      (∀ t, M.mem t U ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ ∃ w, M.mem w W ∧ Triple t x y w) := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨V,hv⟩ := ZF.exists_cartesianProduct zf (pairs Z) Y W
  obtain ⟨U,hu⟩ := ZF.exists_cartesianProduct zf (pairs Z) X V
  have vs := ZF.infinite_product_l (pairs Z) zf hw0 inf hy hw hv
  refine ⟨U,ZF.infinite_product_l (pairs Z) zf hw0 inf hx vs hu,fun t => ?_⟩
  rw [hu t]
  constructor
  · rintro ⟨x,hx,v,hv',tv⟩
    obtain ⟨y,hy,w,hw,vw⟩ := (hv v).mp hv'
    exact ⟨x,hx,y,hy,w,hw,v,tv,vw⟩
  · rintro ⟨x,hx,y,hy,w,hw,v,tv,vw⟩
    exact ⟨x,hx,v,(hv v).mpr ⟨y,hy,w,hw,vw⟩,tv⟩

theorem Parameters.triples {X Y W}
    (hx : M.CardinalLessOrEqual (pairs Z) X θ) (hy : M.CardinalLessOrEqual (pairs Z) Y θ)
    (hw : M.CardinalLessOrEqual (pairs Z) W θ) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) U θ ∧
      (∀ t, M.mem t U ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ ∃ w, M.mem w W ∧ Triple t x y w) :=
  bounded_triples params.omega params.infinite hx hy hw

end Erdos739.Prep
