module

public import Erdos739.LemmaFour

@[expose] public section

/-!
# From name coverage to the columns in equation (1)

First lift the dense common decisions of (4) to the larger order.
An arbitrary name can have a different check base and be a function
only below a condition. Forced equality on the relevant cone suffices
to transfer the column to such a name.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {C S F π σ k t : M.Domain}

/-- Change both the name and the base of the checked arguments. -/
theorem entry_of_equal (zf : M.Models ZF) (ord : Cond_order_d M B R z)
    (bb : M.mem b B) (cb : M.mem c B) (ub : Below_d M B R z u b) (uc : Below_d M B R z u c)
    (ns : Name_d M B σ) (nt : Name_d M B τ) (eq : Eq_force_d M B R z u σ τ)
    (entry : Nentry_d B R z b σ x k u) : Nentry_d B R z c τ x k u := by
  obtain ⟨w,pair⟩ := (kpair_interpretation_l M zf.1 (KP.exists_pair (ZF.modelsKP zf))).total x k
  obtain ⟨s,cs,hs,_⟩ := zf_check_l M zf bb w
  obtain ⟨t,ct,ht,_⟩ := zf_check_l M zf cb w
  have mem := (nentry_iff_mem zf ord bb ub ns pair cs).mp entry
  have st := check_force_bases_l ord zf bb cb cs ct ub.1 ub.2.2 uc.2.2
  exact (nentry_iff_mem zf ord cb uc nt pair ct).mpr
    (mem_force_right_l ord zf ht ns nt eq (mem_force_left_l ord zf hs ht ns st mem))

/-- Lift common decisions to a dense set in the original cone. -/
theorem Restriction.agrees (res : Restriction Z d B R C S ξ π) (ua : Entry_d M u a π)
    (nt : Name_d M C τ) (dense : Dense_d M C S d.z (AgreesAt C S d.z d.b τ x y) a) :
    Dense_d M B R d.z (AgreesAt B R d.z d.b τ x y) u := by
  obtain ⟨ub,un,_⟩ := (res.cut u a).mp ua
  have proj := res.complete
  intro v vu
  obtain ⟨c,vc⟩ := proj.total v vu.1 vu.2.1
  obtain ⟨w,wc,k,xk,yk⟩ := dense c (proj.mono u a ub un ua v c vu vc)
  obtain ⟨r,rv,rw⟩ := proj.lift v c vu.1 vu.2.1 vc w wc
  exact ⟨r,rv,k,(res.entry rw nt).mpr xk,(res.entry rw nt).mpr yk⟩

/-- For a name assigned to stage ξ, (4) gives the full-order
agreement requirement everywhere, regardless of later columns. -/
theorem Stage.respects (O : Stage (pairs Z) d H α B R) (P : Stage (pairs Z) d H ξ C S)
    (base : Base Z d) (oa : M.IsOrdinal α) (ia : M.mem ξ α) (slot : AtStage H ξ C S)
    (name : Entry_d M ξ τ d.N) (nt : Name_d M C τ)
    (graph : GraphTables M B d.z T W) (tab : ColumnTable M B d.z ξ F) (t : M.Domain) :
    Forcing.Respects M B R d.z T F d.b τ t := by
  obtain ⟨π,res⟩ := O.restriction P base (oa.mem ia) (oa.transitive ξ ia)
  intro u ut x y edge same
  obtain ⟨a,ua⟩ := res.complete.total u ut.1 ut.2.1
  exact res.agrees ua nt (O.agreement base.toValid P res.cut slot name graph tab ua edge same)

/-- Every map name on a cone has an earlier name at some slot,
forced equal to it there. This is the name selection problem of §4. -/
def Covers (d : Setup M) (H α B R : M.Domain) : Prop :=
  ∀ b p τ, M.mem b B → M.mem p B → MapName M B R d.z d.L d.θ b p τ →
    ∀ t, Below_d M B R d.z t b → Below_d M B R d.z t p →
      ∃ ξ C S σ, M.mem ξ α ∧ AtStage H ξ C S ∧ Entry_d M ξ σ d.N ∧ Name_d M C σ ∧
        Eq_force_d M B R d.z t σ τ

theorem Stage.bookkeeping {Λ} (O : Stage (pairs Z) d H α B R)
    (base : Base Z d) (tower : Tower Z d Λ H) (oa : M.IsOrdinal α)
    (graph : GraphTables M B d.z T W) (cover : Covers d H α B R) :
    Bookkeeping M B R d.z d.L d.θ d.ω T := by
  have zf := ZFC.models_zf_l Z
  have ok := base.toValid
  obtain ⟨db,_,top⟩ := base.top O
  intro b p τ bb pb typed t tb tp
  obtain ⟨i,C,S,σ,ia,slot,name,ns,eq⟩ := cover b p τ bb pb typed t tb tp
  have P := tower.sound slot
  have ns' := O.name_inclusion P (oa.transitive i ia) ns
  obtain ⟨_,_,_,_,_,_,nt,_⟩ := typed
  obtain ⟨F,tab⟩ := O.column_table ok i
  have same := O.respects P base oa ia slot name ns graph tab t
  refine ⟨F,O.column_order ok ia tab,?_⟩
  intro u ut x y edge clash v vu
  obtain ⟨w,wv,k,xk,yk⟩ := same u ut x y edge clash v vu
  have wt := below_trans_l O.order tb.1 (below_trans_l O.order ut.1 wv vu) ut
  have wb := below_trans_l O.order bb wt tb
  have ew := (regular_eq_l O.order zf ns' nt).1 t w tb.1 wt eq
  have wd : Below_d M B R d.z w d.b := ⟨wt.1,wt.2.1,top w wt.1⟩
  exact ⟨w,wv,k,entry_of_equal zf O.order db bb wd wb ns' nt ew xk,
    entry_of_equal zf O.order db bb wd wb ns' nt ew yk⟩

end Erdos739.Direct
