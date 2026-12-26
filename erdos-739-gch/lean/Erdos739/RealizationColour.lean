module

public import Erdos739.RealizationDecision

@[expose] public section

/-! # The colour at the final vertex in equation (11) -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ a f u x : M.Domain}

/-- Odd and omitted by the union column on the final ladder. -/
set_predicate Available / available_m (ω E Y G c) in M :=
  ⟪c ∈ ω ∧ ¬ c ∈ E ∧ ∀ x ∈ Y, ¬ entry_sat_l(x,c,G)⟫

structure Planned (Z : M.Models ZFC) (setup : Setup M) (A : Q.State M)
    (π δ F Y f u ξ c W : M.Domain) : Prop where
  app : Appended (pairs Z) setup.ω A.length δ F f u ξ c W
  labelled : ∀ j k, Entry_d M ξ j π → Entry_d M j k f → k = c
  choice : (∃ j, Entry_d M ξ j π ∧ Entry_d M j c f) ∨
    (Available setup.ω setup.E Y W c ∧
      ∀ k, Available setup.ω setup.E Y W k → c = k ∨ M.mem c k)

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

theorem top_lt (xy : M.mem x Y) : M.mem x δ :=
  (run.bd.valid.ladders.1 x δ ((run.bd.joined.edge x).mpr ⟨rfl,xy⟩)).2.1

theorem plan (af : Entry_d M a f P) (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (xk : M.mem ξ K) : ∃ c W, Planned Z setup A π δ F Y f u ξ c W := by
  have zf := ZFC.models_zf_l Z
  have ok := run.base.toValid
  by_cases labelled : ∃ j, Entry_d M ξ j π
  · obtain ⟨j,xj⟩ := labelled
    have fn := run.profiles.1.row af
    obtain ⟨c,ce,jc⟩ := fn.2.2 j (run.label.2.1 ξ j xj).2
    obtain ⟨W,app⟩ := run.bd.append run.h run.all af hu xk ((ok.params.even c).mp ce).1
    refine ⟨c,W,app,?_,.inl ⟨j,xj,jc⟩⟩
    intro l k xl lk
    exact fn.1.2 j k c (run.label.1.2 _ _ _ xl xj ▸ lk) jc
  obtain ⟨_,_,_,_,_,out,xi⟩ := (run.bd.support ξ).mp xk
  obtain ⟨G,col,fn⟩ := run.h.column run.all af hu out xi run.bd.cut
  have om := col.omits run.h ok run.ow run.all af hu out xi
    (fun x => (run.bd.tops x).mp) δ
  obtain ⟨l,lw,_,odd,miss⟩ := om setup.z ok.zero_mem
  obtainₛ U,read := ⟪k ∈ setup.ω | Available(setup.ω,setup.E,Y,G,k)⟫
  have ord := ok.params.omega.isOrdinal (ZF.modelsKP zf)
  obtain ⟨c,cu,least⟩ := ord.least_eq_l Z.1 (A := U) (fun k h => ((read k).mp h).1)
    ⟨l,(read l).mpr ⟨lw,lw,odd,fun x xy => miss x xy (run.top_lt xy)⟩⟩
  obtain ⟨cw,good⟩ := (read c).mp cu
  obtain ⟨W,map,dc,rest⟩ := append_value fn run.bd.joined.len cw
  have equiv (k) : Available setup.ω setup.E Y G k ↔ Available setup.ω setup.E Y W k :=
    ⟨fun h => ⟨h.1,h.2.1,fun x xy xk => h.2.2 x xy
      ((rest.2 x k).mpr ⟨run.top_lt xy,xk⟩)⟩,
     fun h => ⟨h.1,h.2.1,fun x xy xk => h.2.2 x xy ((rest.2 x k).mp xk).2⟩⟩
  exact ⟨c,W,⟨map,dc,G,col,rest⟩,fun j _ xj => (labelled ⟨j,xj⟩).elim,
    .inr ⟨(equiv c).mp good,fun k h => least k ((read k).mpr ⟨h.1,(equiv k).mpr h⟩)⟩⟩

end Run

end Erdos739.Direct.Ladder
