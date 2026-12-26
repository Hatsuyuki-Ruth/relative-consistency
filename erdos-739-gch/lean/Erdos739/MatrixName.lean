module

public import Erdos739.DirectPlan
public import Erdos739.DirectCoverage

@[expose] public section

/-! # The name coded by a matrix of maximal antichains

An entry with answer k at vertex i and condition p contributes the
checked ordered pair (i,k) with condition p. The code depends only on
the matrix and the common check base. -/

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

set_predicate CheckedCell / checkedCell_m (b F s p) in M :=
  ⟪∃ i f k a, entry_sat_l(i,f,F) ∧ entry_sat_l(p,k,f) ∧ kpair_sat_l(a,i,k) ∧ check_sat_l(b,a,s)⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate MatrixName / matrixName_m[𝒞] (b F τ) in M using I :=
  ⟪relationSet(τ) ∧ ∀ s p, entry_sat_l(s,p,τ) ↔ CheckedCell(b,F,s,p)⟫

end

theorem MatrixName.unique (e : Extensional M) (a : MatrixName (pairs Z) b F σ)
    (c : MatrixName (pairs Z) b F τ) : σ = τ :=
  relation_eq e a.1 c.1 (fun s p => (a.2 s p).trans (c.2 s p).symm)

theorem Matrix.code (mat : Matrix Z d B R F) (bb : M.mem d.b B) :
    ∃ τ, Name_d M B τ ∧ MatrixName (pairs Z) d.b F τ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct zf (pairs Z) d.L d.θ
  obtain ⟨S,im,names⟩ := check_image_l zf bb X
  let env := (⟨fun _ => d.b,fun _ => d.b⟩ : Env M 1).push F
  let φ : BinarySchema 2 :=
    {code := closedₛ (checkedCell_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat s p : φ.denote env s p ↔ CheckedCell d.b F s p := readₛ checkedCell_sat_l Z.1 ..
  obtain ⟨τ,nt,mem,read⟩ := name_comp_l M zf φ env B S names
  refine ⟨τ,nt,?_,fun s p => (read s p).trans ⟨fun h => (sat s p).mp h.2.2,?_⟩⟩
  · intro a ha
    obtain ⟨s,p,_,_,pair,_⟩ := (mem a).mp ha
    exact ⟨s,p,pair⟩
  · intro cell
    obtain ⟨i,f,k,a,hf,pk,code,ck⟩ := cell
    obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
    have il := (mat.1.2.2 i).mpr ⟨f,hf⟩
    have ax := (prod a).mpr ⟨i,il,k,fn.output_mem_of_pairMember pk,code⟩
    exact ⟨(im s).mpr ⟨a,ax,ck⟩,(maxA.1.1 p (fn.input_mem_of_pairMember pk)).1,
      (sat s p).mpr ⟨i,f,k,a,hf,pk,code,ck⟩⟩

/-- Every generic accepts a condition from each ground maximal antichain. -/
theorem meets_maximal {G : M.Domain → Prop} (r : Run M B R z G)
    (maxA : Max_antichain_d M B R z A) : ∃ p, M.mem p A ∧ G p := by
  have zf := ZFC.models_zf_l r.zfc
  obtainₛ D, read := ⟪s ∈ B | ∃ p ∈ A, entry_sat_l(s,p,R)⟫
  have dense : Dense_d M B R z (fun s => M.mem s D) r.b := by
    intro q qb
    obtain ⟨p,pa,s,sq,sp⟩ := maxA.2 q qb.1 qb.2.1
    exact ⟨s,sq,(read s).mpr ⟨sq.1,p,pa,sp⟩⟩
  obtain ⟨s,gs,sd⟩ := r.gen.meets r.b r.accepted D dense
  obtain ⟨_,p,pa,sp⟩ := (read s).mp sd
  exact ⟨p,pa,r.gen.upward s p gs (maxA.1.1 p pa).1 sp⟩

/-- A regular predicate holds at p if it is witnessed in every generic
through p. Here countability is solely an external property of the model. -/
theorem of_generics {P : M.Domain → Prop} (O : Cond_order_d M B R z)
    (ct : ∃ e : Nat → M.Domain, Function.Surjective e)
    (reg : Regular_d M B R z P) (pb : M.mem p B) (pn : p ≠ z)
    (hit : ∀ G, Generic_d M B R z G → G p → ∃ q, G q ∧ P q) : P p := by
  obtain ⟨e,onto⟩ := ct
  apply reg.2 p pb pn
  intro t tp
  obtain ⟨G,gen,gt⟩ := internal_generic_l O e onto tp.1 tp.2.1
  obtain ⟨q,gq,good⟩ := hit G gen (gen.upward t p gt pb tp.2.2)
  obtain ⟨s,gs,st,sq⟩ := gen.directed t q gt gq
  obtain ⟨sb,sn⟩ := gen.proper s gs
  exact ⟨s,⟨sb,sn,st⟩,reg.1 q s (gen.proper q gq).1 ⟨sb,sn,sq⟩ good⟩

end Erdos739.Direct
