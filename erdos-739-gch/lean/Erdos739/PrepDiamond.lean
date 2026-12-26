module

public import Erdos739.PrepGuess

@[expose] public section

/-!
# Functional diamond for the preparation product

Given a function and a club in the extension, name both the
function and the map taking β to the first club element above β. The
dense set from the preceding module guesses the former on an initial
segment closed under the latter. Both the function and
the club may be new.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing YesMetaZFC.SetTheory.Ideal

theorem club_map (Z : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {θ C} (ord : M.IsOrdinal θ) (club : Oc_club_d θ C) :
    ∃ g, M.IsSetFunctionFromTo I g θ θ ∧
      ∀ j c, M.PairMember I j c g → M.mem j c ∧ M.mem c C := by
  obtainₛ g, fn, read := ⟪j ∈ θ ↦ c ∈ θ | j ∈ c ∧ c ∈ C ∧ ∀ v ∈ c, v ∈ C → ¬ j ∈ v⟫ using I
  case total =>
    intro j hj
    obtain ⟨x,hx,jx⟩ := club.2 j hj
    obtainₛ S, spec := ⟪v ∈ C | j ∈ v⟫
    obtain ⟨c,hc,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      (show ∃ a, M.mem a S from ⟨x,(spec x).mpr ⟨hx,jx⟩⟩)
    obtain ⟨cc,jc⟩ := (spec c).mp hc
    exact ⟨c,jc,cc,fun v vc hv jv => least v ((spec v).mpr ⟨hv,jv⟩) vc⟩
  case unique =>
    rintro j _ c k ⟨jc,cc,minc⟩ ⟨jk,kc,mink⟩
    rcases ord.compare_eq_l Z.1 (club.1.1 c cc) (club.1.1 k kc) with eq | ck | kc'
    · exact eq
    · exact (mink c ck cc jc).elim
    · exact (minc k kc' kc jk).elim
  case bound => exact fun _ c _ h => club.1.1 c h.2.1
  refine ⟨g, fn, fun j c jc => ?_⟩
  obtain ⟨_,lt,cc,_⟩ := (read j c).mp jc
  exact ⟨lt,cc⟩

variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop} {r : Run M B R z G}
  {T H : r.N.Domain} (tables : Tables r θ L E T H)
  (O : ProductOrder (pairs r.zfc) ω θ L E B R z) (params : Parameters (pairs r.zfc) ω θ L E)

theorem old_entry {τ p j c} {f : r.N.Domain}
    (val : Qval_d M B R z G τ f) (gp : G p) (h : Old_value_d M B R z r.b τ p j c) :
    r.N.PairMember (pairs r.extZ) (r.j j) (r.j c) f := by
  obtain ⟨s,cs,t,ct,force⟩ := h
  exact (nentry_truth_l (ZFC.models_zf_l r.zfc) r.order r.gen r.accepted val r.j r.checks j c).mp
    ⟨p,gp,s,t,cs,ct,force⟩

include tables O params

/-- One coordinate guesses the first function and is closed under the
second. Both functions are arbitrary sets of the extension. -/
theorem Tables.guess_closed {f g}
    (hf : r.N.IsSetFunctionFromTo (pairs r.extZ) f (r.j θ) (r.j θ))
    (hg : r.N.IsSetFunctionFromTo (pairs r.extZ) g (r.j θ) (r.j θ)) :
    ∃ i, r.N.mem i (r.j θ) ∧ (∃ j, r.N.mem j i) ∧
      (∀ j, r.N.mem j i → ∃ c, r.N.mem c i ∧ r.N.PairMember (pairs r.extZ) j c g) ∧
      ∃ w, r.N.PairMember (pairs r.extZ) i w H ∧ r.N.IsRestrictionOf (pairs r.extZ) w f i := by
  have zf := ZFC.models_zf_l r.zfc
  obtain ⟨τ,p,x,vf,gp,hτ,gx,xb,xp⟩ := r.name_for_map hf
  obtain ⟨σ,q,y,vg,gq,hσ,gy,_,yq⟩ := r.name_for_map hg
  obtain ⟨a,ga,ax,ay⟩ := r.common gx gy
  have bb := (r.gen.proper _ r.accepted).1
  have pb := (r.gen.proper _ gp).1
  have qb := (r.gen.proper _ gq).1
  have ab := below_trans_l r.order bb ax xb
  have first := Certified.restrict r.order zf hτ bb pb ab (below_trans_l r.order pb ax xp)
  have second := Certified.restrict r.order zf hσ bb qb ab (below_trans_l r.order qb ay yq)
  let b := r.b
  obtainₛ S, spec := ⟪u ∈ B | GuessHit(B,R,z,b,τ,σ,u)⟫
  have dense : Dense_d M B R z (fun u => M.mem u S) a := by
    intro t ta
    obtain ⟨u,ut,hit⟩ := guess_dense O params first second t ta
    exact ⟨u,ut,(spec u).mpr ⟨ut.1,hit⟩⟩
  obtain ⟨u,gu,us⟩ := r.gen.meets a ga S dense
  obtain ⟨_,d,A,F,l,D,code,i,il,⟨k,ki⟩,hit,dec⟩ := (spec u).mp us
  let s : State M := ⟨d,A,F,l,D⟩
  have cs : Chosen G s := ⟨u,gu,code⟩
  have it := r.mem.mpr (params.theta.1.transitive _ (chosen_valid r O s cs).len i il)
  refine ⟨r.j i,it,⟨r.j k,r.mem.mpr ki⟩,?_,?_⟩
  · intro t ht
    obtain ⟨j,ji,rfl⟩ := (r.full i t).mp ht
    obtain ⟨c,ci,jc⟩ := dec j ji
    exact ⟨r.j c,r.mem.mpr ci,old_entry (r := r) vg gu jc⟩
  · obtain ⟨w,iw⟩ := (tables.guesses.2.1 _).mp it
    have hw := tables.guesses.2.2 _ _ iw
    have eq t (ht : r.N.mem t (r.j i)) : AgreeAt (pairs r.extZ) w f t := by
      obtain ⟨j,ji,rfl⟩ := (r.full i t).mp ht
      obtain ⟨c,_,cell,jc⟩ := hit j ji
      have wc := tables.guess_entry cs (i := i) (j := j) (c := c) cell iw
      have fc := old_entry (r := r) vf gu jc
      intro v
      exact ⟨fun wv => (hw.1.2 _ _ _ wc wv) ▸ fc, fun fv => (hf.1.2 _ _ _ fc fv) ▸ wc⟩
    refine ⟨w,iw,hw.1.1,fun t v => ?_⟩
    constructor
    · intro wv
      have ti := hw.input_mem_of_pairMember wv
      exact ⟨ti,(eq t ti v).mp wv⟩
    · exact fun h => (eq t h.1 v).mpr h.2

theorem Tables.diamond : FunctionalDiamond (pairs r.extZ) H (r.j θ) := by
  obtain ⟨fn,dom,typed⟩ := tables.guesses
  refine ⟨fn,dom,typed,fun f hf C club => ?_⟩
  obtain ⟨g,hg,above⟩ := club_map (ZFC.models_zf_l r.extZ) (pairs r.extZ)
    (preservation r O params).omegaOne.1 club
  obtain ⟨i,it,⟨k,ki⟩,closed,hit⟩ := tables.guess_closed O params hf hg
  have unbounded j (ji : r.N.mem j i) : ∃ c, r.N.mem c i ∧ r.N.mem j c ∧ r.N.mem c C := by
    obtain ⟨c,ci,jc⟩ := closed j ji
    exact ⟨c,ci,above j c jc⟩
  obtain ⟨c,ci,_,cc⟩ := unbounded k ki
  exact ⟨i,club.1.2 i it ⟨⟨c,ci,cc⟩,unbounded⟩,hit⟩

end Erdos739.Prep
