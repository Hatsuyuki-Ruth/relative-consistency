module

public import Erdos739.PrepCover

@[expose] public section

/-!
# Finding the required pair at a closure point

It suffices to find two aligned conditions. At a closure point δ of
cofinality θ, the part of the δ-th condition's countable support below δ is
bounded by some β < δ. A representative of its β-pattern has index and support
strictly below δ. This yields the pair without selecting a full Δ-system.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

variable {ω θ L E : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (ch : ∀ P, M.IsPowerSetOf P ω → M.CardinalLessOrEqual (pairs Z) P θ)

include params ch

theorem closed_at (S : M.Domain) :
    ∃ δ, M.mem δ L ∧ M.IsCofinality (pairs Z) θ δ ∧
      ∀ β, M.mem β δ → Covers (pairs Z) ω θ L E S β δ := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ f, fn, gr := ⟪β ∈ L ↦ h ∈ L | h ∈ L ∧ Covers(ω,θ,L,E,S,β,h) ∧
    ∀ a ∈ h, ¬ Covers(ω,θ,L,E,S,β,a)⟫ using I
  case total =>
    intro β bl
    obtain ⟨h,hl,good⟩ := cover_exists params ch S bl
    obtainₛ A, spec := ⟪a ∈ L | Covers(ω,θ,L,E,S,β,a)⟫ using I
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ a, M.mem a A from ⟨h,(spec h).mpr ⟨hl,good⟩⟩)
    obtain ⟨vl,ok⟩ := (spec v).mp hv
    exact ⟨v,vl,ok,fun a av ha => least a
      ((spec a).mpr ⟨params.lambda.1.transitive _ vl a av,ha⟩) av⟩
  case unique =>
    rintro _ _ a v ⟨al,ha,ma⟩ ⟨vl,hv,mv⟩
    rcases params.lambda.1.compare_eq_l Z.1 al vl with eq | av | va
    · exact eq
    · exact (mv a av ha).elim
    · exact (ma v va hv).elim
  have tl := mem_hartogs zf params.theta.1 params.lambda
  have wl := params.lambda.1.transitive _ tl _ (params.omega_lt zf)
  obtain ⟨C,club,read⟩ := oc_fn_club_l I zf params.omega wl params.regular.2
    (fn0_of_function_l (ZF.modelsKP zf) fn)
  obtain ⟨δ,dc,cof⟩ := oc_club_cf_member_l I Z params.regular.2 params.regular.1 tl club
  obtain ⟨dl,lim,closed⟩ := (read δ).mp dc
  refine ⟨δ,dl,cof,fun β bd => ?_⟩
  obtain ⟨h,_,bh⟩ := fn.2.2 β (params.lambda.1.transitive _ dl _ bd)
  have hd := closed β h bd bh
  have good := ((gr β h).mp bh).2.2.1
  exact fun key app => (good key app).mono (lim.1.transitive _ hd)

theorem thinning : Thinning (pairs Z) ω θ L E := by
  intro S total
  have zf := ZFC.models_zf_l Z
  obtain ⟨δ,dl,cof,closed⟩ := closed_at params ch S
  obtain ⟨u,k,t,tag⟩ := total δ dl
  let A := u.support
  obtainₛ X, cut := ⟪x ∈ A | x ∈ δ⟫
  have sub : M.MemberSubset X δ := fun x hx => ((cut x).mp hx).2
  have small := restrict_bound zf (X := X) (fun x hx => ((cut x).mp hx).1) tag.1.2.2.1
  obtain ⟨β,bd,xb⟩ := strict_bound cof sub (params.omega_lt zf) small
  obtain ⟨key,pat⟩ := pattern_exists β tag
  have app : Appears (pairs Z) ω θ L E S β key L :=
    appears_iff.mpr ⟨δ,dl,u,k,t,tag,tag.1.2.1,pat⟩
  obtain ⟨i,hi,s,k',t',left,below,same⟩ := appears_iff.mp (closed β bd key app)
  obtain ⟨rfl,rfl,align,eq⟩ := same_pattern tag.1 below
    (fun x hx xd => xb x ((cut x).mpr ⟨hx,xd⟩)) same pat
  have ne : i ≠ δ := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) δ (e ▸ hi)
  exact ⟨i,δ,s,u,_,_,ne,left,tag,align,eq⟩

omit ch in
theorem ground_thinning (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    Thinning (pairs Z) ω θ L E := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I zf params.omega, ZF.exists_inclusionInjection zf I (fun _ => id)⟩
  apply thinning params
  intro P pow
  obtain ⟨f,bij⟩ := ground_gch Z gch ω ω P θ params.omega inf pow params.theta
  exact ⟨f,bij.1⟩

end Erdos739.Prep
