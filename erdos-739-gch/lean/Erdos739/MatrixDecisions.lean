module

public import Erdos739.MatrixValue
public import YesMetaZFC.Model.Forcing.Stage.AntichainDense

@[expose] public section

/-! # Coding a map on a cone by a single matrix

At each vertex choose a maximal antichain consisting of conditions that
decide the value below t or are incompatible with t. In the second case
use the default answer zero. All the choices are made in the ground model. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {Z : M.Models ZFC}
  {α β γ δ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
  {F i j k ρ σ η A P D U V Y L θ ω E Λ C S t p q : M.Domain}

set_predicate Answer / answer_m (B R z b t τ i p k) in M :=
  ⟪(below_sat_l(B,R,z,p,t) ∧ old_value_sat_l(B,R,z,b,τ,p,i,k)) ∨
    (¬ Cmp_d(B,R,z,p,t) ∧ Formula.satisfies_extensionalEq_iff_eq(k,z))⟫

section
variable (I : 𝒞.Interpretation M)
set_predicate DecisionRow / decisionRow_m[𝒞] (B R z b t τ θ i f) in M using I :=
  ⟪∃ A, (antichain_sat_l(B,R,z,A) ∧
    ∀ q ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) → ∃ p ∈ A, Cmp_d(B,R,z,q,p)) ∧
    functionFromTo(f,A,θ) ∧ ∀ p k, entry_sat_l(p,k,f) → Answer(B,R,z,b,t,τ,i,p,k)⟫
end

variable (O : Stage (pairs Z) d H α B R) (base : Base Z d)
  (map : Prep.Certified M B R d.z b t τ d.L d.θ)
include O base map

theorem decision_row (il : M.mem i d.L) :
    ∃ f, DecisionRow (pairs Z) B R d.z b t τ d.θ i f := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨bb,_,top⟩ := base.top O
  have zt := base.toValid.zero_lt_theta
  obtainₛ D, spec := ⟪p ∈ B | ∃ k ∈ d.θ, Answer(B,R,d.z,b,t,τ,i,p,k)⟫
  have dense : Dense_d M B R d.z (fun p => M.mem p D) d.b := by
    intro q qb
    by_cases cmp : Cmp_d M B R d.z q t
    · obtain ⟨s,sq,st⟩ := cmp
      obtain ⟨a,c,ca,cc,fn⟩ := map.typed
      have below : Below_d M B R d.z s t := ⟨sq.1,sq.2.1,st⟩
      obtain ⟨p,ps,k,kt,dec⟩ := old_value_dense_l O.order zf fn map.base map.below ca cc il s below
      exact ⟨p,below_trans_l O.order qb.1 ps sq,(spec p).mpr
        ⟨ps.1,k,kt,.inl ⟨below_trans_l O.order map.below.1 ps below,dec⟩⟩⟩
    · exact ⟨q,below_refl_l O.order qb.1 qb.2.1,(spec q).mpr ⟨qb.1,d.z,zt,.inr ⟨cmp,rfl⟩⟩⟩
  obtain ⟨A,anti,sub,full⟩ := antichain_dense_l Z O.order bb dense
  have maxA : Max_antichain_d M B R d.z A :=
    ⟨anti,fun q hq nq => full q ⟨hq,nq,top q hq⟩⟩
  obtainₛ f, fn, read := ⟪p ∈ A ↦ k ∈ d.θ | k ∈ d.θ ∧ Answer(B,R,d.z,b,t,τ,i,p,k)⟫ using (pairs Z)
  case total => exact fun p pa => ((spec p).mp (sub p pa).1).2
  case unique =>
    intro p _ k c h l
    have cmp (pt : Below_d M B R d.z p t) : Cmp_d M B R d.z p t :=
      ⟨p,below_refl_l O.order pt.1 pt.2.1,pt.2.2⟩
    rcases h.2 with h | h <;> rcases l.2 with l | l
    · exact map.unique O.order zf h.1 h.2 l.2
    · exact (l.1 (cmp h.1)).elim
    · exact (h.1 (cmp l.1)).elim
    · exact h.2.trans l.2.symm
  exact ⟨f,A,maxA,fn,fun p k pk => ((read p k).mp pk).2.2⟩

theorem decision_matrix :
    ∃ F, Matrix Z d B R F ∧
      ∀ i f, Entry_d M i f F → ∀ p k, Entry_d M p k f → Answer B R d.z b t τ i p k := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct zf I B d.θ
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet zf X
  let env := ((((((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push d.z).push b).push t).push
    τ).push d.θ
  let φ : BinarySchema 7 :=
    {code := closedₛ (decisionRow_m kpair_convention_l (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i f : φ.denote env i f ↔ DecisionRow I B R d.z b t τ d.θ i f :=
    readₛ decisionRow_sat_l I Z.1 ..
  have total i (il : M.mem i d.L) : ∃ f, M.mem f Y ∧ φ.denote env i f := by
    obtain ⟨f,row⟩ := decision_row O base map il
    refine ⟨f,(pow f).mpr ?_,(sat i f).mpr row⟩
    obtain ⟨A,maxA,fn,_⟩ := row
    intro a af
    obtain ⟨p,k,code⟩ := fn.1.1 a af
    have pk : Entry_d M p k f := ⟨a,code,af⟩
    exact (prod a).mpr ⟨p,(maxA.1.1 p (fn.input_mem_of_pairMember pk)).1,
      k,fn.output_mem_of_pairMember pk,code⟩
  obtain ⟨F,seq,chosen⟩ := ZFC.uniformize_formula_l I Z φ env total
  have row i f (hf : Entry_d M i f F) := (sat i f).mp (chosen i f hf)
  refine ⟨F,⟨⟨base.params.lambda.1,seq.1,seq.2.1⟩,fun i f hf => ?_⟩,fun i f hf => ?_⟩
  · obtain ⟨A,maxA,fn,_⟩ := row i f hf
    exact ⟨A,maxA,fn⟩
  · obtain ⟨_,_,_,answers⟩ := row i f hf
    exact answers

/-- Default values away from t cannot alter the map in a generic
containing t. The equality is forced on the whole cone, even if the
two checks use different bases. -/
theorem MatrixName.eq_force (name : MatrixName (pairs Z) d.b F σ)
    (ct : ∃ e : Nat → M.Domain, Function.Surjective e)
    (mat : Matrix Z d B R F) (ns : Name_d M B σ)
    (answers : ∀ i f, Entry_d M i f F → ∀ p k, Entry_d M p k f → Answer B R d.z b t τ i p k) :
    Eq_force_d M B R d.z t σ τ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨bb,_,top⟩ := base.top O
  apply of_generics O.order ct (regular_eq_l O.order zf ns map.name) map.below.1 map.below.2.1
  intro G gen gt
  obtain ⟨r⟩ := run_exists Z O.order gen
  have gb := gen.upward t d.b gt bb (top t map.below.1)
  have gc := gen.upward t b gt map.base map.below.2.2
  obtain ⟨v,vs⟩ := name_value_l (R := R) (z := d.z) (U := G) ns
  obtain ⟨w,wt⟩ := name_value_l (R := R) (z := d.z) (U := G) map.name
  apply (qval_eq_l O.order zf gen vs wt).mpr
  have fv := name.function r gb vs mat
  obtain ⟨a,c,ca,cc,fn⟩ := map.typed
  have fw := fn_name_val_l O.order zf gen fn gt (check_at r gc _ _ ca) (check_at r gc _ _ cc) wt
  have sub x y (xy : Entry_d r.N x y v) : Entry_d r.N x y w := by
    obtain ⟨i,f,p,k,hf,gp,pk,rfl,rfl⟩ := (name.entry r gb vs x y).mp xy
    obtain ⟨s,_,sp,st⟩ := r.common gp gt
    have ans := (answers i f hf p k pk).resolve_right (fun h => h.1 ⟨s,sp,st.2.2⟩)
    obtain ⟨u,cu,l,cl,force⟩ := ans.2
    exact (nentry_truth_l zf O.order gen gc wt r.j (check_at r gc) i k).mp
      ⟨p,gp,u,l,cu,cl,force⟩
  refine relation_eq r.extZ.1 fv.1.1 fw.1.1 (fun x y => ⟨sub x y,?_⟩)
  intro xy
  obtain ⟨k,_,xk⟩ := fv.2.2 x (fw.input_mem_of_pairMember xy)
  exact fw.1.2 x k y (sub x k xk) xy ▸ xk

end Erdos739.Direct
