module

public import Erdos739.DirectSize

@[expose] public section

/-!
# Bounding representatives of restricted conditions

For β below Λ, at most λ distinct restrictions to β occur. For each such
restriction of an element of A take the least bound on the support
of a representative. Regularity of Λ bounds all these choices at once.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ A C S δ h : M.Domain}

section
variable (P : 𝒞.Interpretation M)

set_predicate Seen / seen_m[𝒞] (A β x h) in M using P :=
  ⟪∃ v ∈ A, Restricts(β,v,x) ∧ ∃ a K T, Prep.Triple(v,a,K,T) ∧ K ⊆ h⟫

set_predicate Represents / represents_m[𝒞] (H Λ A β h) in M using P :=
  ⟪∀ C S, AtStage(H,β,C,S) → ∀ x ∈ C, Seen(A,β,x,Λ) → Seen(A,β,x,h)⟫

end

theorem Seen.mono (seen : Seen I A β x h) (sub : M.MemberSubset h δ) : Seen I A β x δ := by
  obtain ⟨v,va,cut,a,K,T,code,sh⟩ := seen
  exact ⟨v,va,cut,a,K,T,code,fun i hi => sub i (sh i hi)⟩

theorem Represents.mono (rep : Represents I H Λ A β h) (sub : M.MemberSubset h δ) :
    Represents I H Λ A β δ := fun C S slot x xc seen => (rep C S slot x xc seen).mono sub

theorem State.Code.support (px : p.Code x) (k : Prep.Triple x a K T) : p.support = K := by
  obtain ⟨_,tri,_⟩ := px
  exact (tri.unique k).2.1

variable (O : Stage (pairs Z) d H Λ B R) (ok : d.Valid Z)
  (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
  (pos : ∀ v, M.mem v A → M.mem v B ∧ v ≠ d.z)
  (tower : Tower Z d Λ H) (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

include O ok hart pos

theorem seen_early (seen : Seen (pairs Z) A β x Λ) :
    ∃ h, M.mem h Λ ∧ Seen (pairs Z) A β x h := by
  obtain ⟨v,va,cut,a,K,T,tri,_⟩ := seen
  obtain ⟨q,qv,hq⟩ := O.unpack (pos v va).1 (pos v va).2
  have eq := qv.support tri
  subst K
  obtain ⟨lt,_,reg⟩ := successor_sizes ok hart
  have tl := mem_hartogs (ZFC.models_zf_l Z) ok.params.theta.1 ok.params.lambda
  obtain ⟨h,hl,sub⟩ := Prep.strict_bound reg hq.sub (hart.1.transitive _ lt _ tl) hq.small
  exact ⟨h,hl,v,va,cut,a,_,T,tri,sub⟩

include tower gch

theorem representative_bound (bl : M.mem β Λ) :
    ∃ h, M.mem h Λ ∧ Represents (pairs Z) H Λ A β h := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨C,S,slot,P⟩ := tower.has β (.inr bl)
  have cs := P.early_size ok gch hart bl
  obtainₛ X, spec := ⟪x ∈ C | Seen(A,β,x,Λ)⟫ using I
  have small := Prep.restrict_bound zf (X := X) (fun x hx => ((spec x).mp hx).1) cs
  obtainₛ Y, im, f, fn, gr := ⟪x ∈ X ↦ h | h ∈ Λ ∧ Seen(A,β,x,h) ∧
    ∀ a ∈ h, ¬ Seen(A,β,x,a)⟫ using I
  case total =>
    intro x hx
    obtain ⟨h,hl,seen⟩ := seen_early O ok hart pos ((spec x).mp hx).2
    obtainₛ D, read := ⟪a ∈ Λ | Seen(A,β,x,a)⟫ using I
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ a, M.mem a D from ⟨h,(read h).mpr ⟨hl,seen⟩⟩)
    obtain ⟨vl,good⟩ := (read v).mp hv
    exact ⟨v,vl,good,fun a av ha => least a
      ((read a).mpr ⟨hart.1.transitive _ vl a av,ha⟩) av⟩
  case unique =>
    rintro _ _ a v ⟨al,ha,ma⟩ ⟨vl,hv,mv⟩
    rcases hart.1.compare_eq_l Z.1 al vl with eq | av | va
    · exact eq
    · exact (mv a av ha).elim
    · exact (ma v va hv).elim
  have yx := ZFC.surjection_bound_l I Z fn (by
    intro a ha
    obtain ⟨x,hx,g⟩ := (im a).mp ha
    exact ⟨x,hx,(gr x a).mpr ⟨hx,g⟩⟩)
  have yl : M.MemberSubset Y Λ := by
    intro a ha
    obtain ⟨_,_,al,_⟩ := (im a).mp ha
    exact al
  obtain ⟨lt,_,reg⟩ := successor_sizes ok hart
  obtain ⟨h,hl,sub⟩ := Prep.strict_bound reg yl lt (Prep.compose_bound zf yx small)
  refine ⟨h,hl,?_⟩
  intro D U slot' x xd seen
  obtain ⟨_,_,seq⟩ := tower.seq
  obtain ⟨rfl,rfl⟩ := AtStage.unique seq.2.1 slot slot'
  obtain ⟨a,ha,xa⟩ := fn.2.2 x ((spec x).mpr ⟨xd,seen⟩)
  exact ((gr x a).mp xa).2.2.1.mono ((hart.1.mem hl).transitive _ (sub a ha))

/-- Close under the representative bounds at an ordinal of cofinality λ. -/
theorem closed_representatives :
    ∃ δ, M.mem δ Λ ∧ M.IsCofinality (pairs Z) d.L δ ∧
      ∀ β, M.mem β δ → Represents (pairs Z) H Λ A β δ := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ f, fn, gr := ⟪β ∈ Λ ↦ h ∈ Λ | h ∈ Λ ∧ Represents(H,Λ,A,β,h) ∧
    ∀ a ∈ h, ¬ Represents(H,Λ,A,β,a)⟫ using I
  case total =>
    intro β bl
    obtain ⟨h,hl,good⟩ := representative_bound O ok hart pos tower gch bl
    obtainₛ D, spec := ⟪a ∈ Λ | Represents(H,Λ,A,β,a)⟫ using I
    obtain ⟨v,hv,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ a, M.mem a D from ⟨h,(spec h).mpr ⟨hl,good⟩⟩)
    obtain ⟨vl,rep⟩ := (spec v).mp hv
    exact ⟨v,vl,rep,fun a av ha => least a
      ((spec a).mpr ⟨hart.1.transitive _ vl a av,ha⟩) av⟩
  case unique =>
    rintro _ _ a v ⟨al,ha,ma⟩ ⟨vl,hv,mv⟩
    rcases hart.1.compare_eq_l Z.1 al vl with eq | av | va
    · exact eq
    · exact (mv a av ha).elim
    · exact (ma v va hv).elim
  obtain ⟨lt,_,reg⟩ := successor_sizes ok hart
  have tl := mem_hartogs zf ok.params.theta.1 ok.params.lambda
  have wl := ok.params.lambda.1.transitive _ tl _ (ok.params.omega_lt zf)
  obtain ⟨C,club,read⟩ := oc_fn_club_l I zf ok.params.omega
    (hart.1.transitive _ lt _ wl) reg (fn0_of_function_l (ZF.modelsKP zf) fn)
  obtain ⟨δ,dc,cof⟩ := oc_club_cf_member_l I Z reg ok.params.regular.2 lt club
  obtain ⟨dl,lim,closed⟩ := (read δ).mp dc
  refine ⟨δ,dl,cof,fun β bd => ?_⟩
  obtain ⟨h,_,bh⟩ := fn.2.2 β (hart.1.transitive _ dl _ bd)
  exact ((gr β h).mp bh).2.2.1.mono (lim.1.transitive _ (closed β h bd bh))

end Erdos739.Direct
