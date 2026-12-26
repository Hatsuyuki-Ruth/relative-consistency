module

public import Erdos739.LadderPrescribe

@[expose] public section

/-! # One extension function for every history at the current step

The dictionary W is indexed by old columns, with the empty set as the
key for a missing column. Thus the extension cannot depend on a future
guess or on any other part of the history. -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
  {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {setup : Setup M} {p q s h₀ : State M} {A A' : Q.State M}
  {α β γ ξ ζ η ρ ω θ L E B R H τ b T S P J D N K G F W X Y U V : M.Domain}
  {i j k a c f g u v l x y t e m n w d z π σ δ one old new : M.Domain}
  {root start tags slots Λ : M.Domain} {r r' : Request M}

structure Policy (Z : M.Models ZFC) (setup : Setup M) (A A' : Q.State M)
    (t one W : M.Domain) : Prop where
  fn : M.IsSetFunction (pairs Z) W
  total : ∀ f, f = setup.z ∨ OldColumn (pairs Z) setup.ω setup.E A.length A.records f →
    ∃ g, Entry_d M f g W
  spec : ∀ {f g}, Entry_d M f g W →
    Prescribe (pairs Z) setup.ω setup.E setup.z A.length A'.length A'.graph A'.records t one f g

theorem policy (ok : setup.Valid Z)
    (ha : A.Valid (pairs Z) setup.ω setup.θ setup.L)
    (hb : A'.Valid (pairs Z) setup.ω setup.θ setup.L) (le : A'.Extends (pairs Z) A)
    (top : Above A.length t A') (ow : M.mem one setup.ω) :
    ∃ W, Policy Z setup A A' t one W := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct zf I A'.length setup.ω
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet zf X
  have bound {ρ f} (sub : M.MemberSubset ρ A'.length)
      (fn : M.IsSetFunctionFromTo I f ρ setup.ω) : M.mem f Y := by
    apply (pow f).mpr
    intro w wf
    obtain ⟨x,c,code⟩ := fn.1.1 w wf
    have xc : Entry_d M x c f := ⟨w,code,wf⟩
    exact (prod w).mpr ⟨x,sub x (fn.input_mem_of_pairMember xc),c,fn.output_mem_of_pairMember xc,code⟩
  obtainₛ V,read := ⟪f ∈ Y | f = setup.z ∨
    OldColumn(setup.ω,setup.E,A.length,A.records,f)⟫ using I
  let env := ((((((((⟨fun _ => setup.ω,fun _ => setup.ω⟩ : Env M 1).push setup.E).push setup.z).push
    A.length).push A'.length).push A'.graph).push A'.records).push t).push one
  let φ : BinarySchema 9 :=
    {code := closedₛ (prescribe_m kpair_convention_l (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat f g : φ.denote env f g ↔ Prescribe I setup.ω setup.E setup.z A.length
      A'.length A'.graph A'.records t one f g := readₛ prescribe_sat_l I Z.1 ..
  have total f (fv : M.mem f V) : ∃ g, M.mem g Y ∧ φ.denote env f g := by
    obtain ⟨g,hg⟩ := prescribe ok ha hb le top ow ((read f).mp fv).2
    exact ⟨g,bound (fun _ => id) hg.1.1,(sat f g).mpr hg⟩
  obtain ⟨W,wf,chosen⟩ := ZFC.uniformize_formula_l I Z φ env total
  refine ⟨W,wf.1,fun f prev => (wf.2.1 f).mp ((read f).mpr ⟨?_,prev⟩),
    fun {f g} fg => (sat f g).mp (chosen f g fg)⟩
  rcases prev with eq | col
  · subst f
    exact (pow _).mpr (fun x xz => (ok.zero x xz).elim)
  exact bound le.1 col.1

end Erdos739.Direct.Ladder
