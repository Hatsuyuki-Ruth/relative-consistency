module

public import Erdos739.DirectBound

@[expose] public section

/-!
# Lemma 5. The Λ-chain condition

A closed ordinal δ of cofinality λ provides an earlier representative
of every restriction below δ. A condition has at most θ indices,
so its restriction to δ already occurs at a smaller cut β. Exact lifting
at δ makes that representative compatible with the condition.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ A C S δ : M.Domain}

theorem State.Valid.move (hp : p.Valid I d H α) (sub : M.MemberSubset p.support β) :
    p.Valid I d H β := ⟨hp.graph,sub,hp.small,hp.family,hp.rule⟩

theorem State.Cut.same (cut : p.Cut I β q) (hp : p.Valid I d H α)
    (bd : M.MemberSubset β δ) (bounded : ∀ i, M.mem i p.support → M.mem i δ → M.mem i β) :
    p.Cut I δ q := by
  refine ⟨cut.1,cut.2.1,fun i f => (cut.2.2 i f).trans ?_⟩
  exact ⟨fun h => ⟨bd i h.1,h.2⟩,fun h =>
    ⟨bounded i ((hp.family.2.1 i).mpr ⟨f,h.2⟩) h.1,h.2⟩⟩

variable (O : Stage (pairs Z) d H Λ B R) (ok : d.Valid Z)
  (hart : M.IsHartogsNumber (pairs Z) Λ d.L) (tower : Tower Z d Λ H)
  (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

include O ok hart tower

/-- For every member of A, find a compatible member of A supported
below δ. Neither maximality nor incompatibility is needed here. -/
theorem Stage.representative (pos : ∀ v, M.mem v A → M.mem v B ∧ v ≠ d.z)
    (dl : M.mem δ Λ) (cof : M.IsCofinality (pairs Z) d.L δ)
    (closed : ∀ β, M.mem β δ → Represents (pairs Z) H Λ A β δ)
    (P : Stage (pairs Z) d H δ C S) (xa : M.mem x A) :
    ∃ y, M.mem y A ∧ M.mem y C ∧ Cmp_d M B R d.z x y := by
  have zf := ZFC.models_zf_l Z
  have od := hart.1.mem dl
  obtain ⟨p,px,hp⟩ := O.unpack (pos x xa).1 (pos x xa).2
  obtainₛ X, part := ⟪i ∈ p.support | i ∈ δ⟫
  have small := Prep.restrict_bound zf (X := X) (fun i hi => ((part i).mp hi).1) hp.small
  have tl := mem_hartogs zf ok.params.theta.1 ok.params.lambda
  obtain ⟨β,bd,sub⟩ := Prep.strict_bound cof (fun i hi => ((part i).mp hi).2) tl small
  obtain ⟨q,hq,cut⟩ := hp.restrict zf (od.mem bd)
  obtain ⟨a,qa⟩ := q.code_exists zf
  obtain ⟨D,U,slot,Q⟩ := tower.has β (.inr (hart.1.transitive _ dl _ bd))
  have seen : Seen (pairs Z) A β a Λ := by
    have ⟨u,tri,_⟩ := px
    exact ⟨x,xa,(restricts_iff px qa).mpr cut,u,_,_,tri,hp.sub⟩
  obtain ⟨y,ya,rest,_,K,_,code,below⟩ := closed β bd D U slot a (Q.pack ok qa hq).1 seen
  obtain ⟨r,ry,hr⟩ := O.unpack (pos y ya).1 (pos y ya).2
  have early := hr.move (β := δ) ((ry.support code).symm ▸ below)
  have le := ((restricts_iff ry qa).mp rest).to_old hr
  have same := cut.same hp (od.transitive β bd) fun i hi id' => sub i ((part i).mpr ⟨hi,id'⟩)
  obtain ⟨s,hs,sp,sr⟩ := hp.lift ok (hart.1.transitive _ dl) same early le
  obtain ⟨v,sv⟩ := s.code_exists zf
  exact ⟨y,ya,(P.pack ok ry early).1,v,O.below ok sv hs px hp sp,
    (O.below ok sv hs ry hr (sr.to_old hs)).2.2⟩

include gch

/-- Each internal antichain is contained in one earlier stage. -/
theorem Stage.antichain_bounded (anti : Antichain_d M B R d.z A) :
    ∃ δ C S, M.mem δ Λ ∧ AtStage H δ C S ∧ M.MemberSubset A C := by
  obtain ⟨δ,dl,cof,closed⟩ := closed_representatives O ok hart anti.1 tower gch
  obtain ⟨C,S,slot,P⟩ := tower.has δ (.inr dl)
  refine ⟨δ,C,S,dl,slot,fun x xa => ?_⟩
  obtain ⟨y,ya,yc,cmp⟩ := O.representative ok hart tower anti.1 dl cof closed P xa
  exact (anti.2 x y xa ya cmp).symm ▸ yc

/-- The parameter of Ccc_d bounds the sizes of the antichains, so a
bound of λ is the Λ-chain condition. -/
theorem Stage.chain_condition : Ccc_d M (pairs Z) d.L B R d.z := by
  intro A anti
  obtain ⟨_,_,_,dl,slot,sub⟩ := O.antichain_bounded ok hart tower gch anti
  exact Prep.restrict_bound (ZFC.models_zf_l Z) sub ((tower.sound slot).early_size ok gch hart dl)

omit O in
theorem Tower.chain_condition (slot : AtStage H α B R) :
    Ccc_d M (pairs Z) d.L B R d.z := by
  have P := tower.sound slot
  obtain ⟨γ,s,seq⟩ := tower.seq
  obtain ⟨v,av,_⟩ := slot
  rcases (s α).mp ((seq.2.2 α).mpr ⟨v,av⟩) with al | eq
  · intro A anti
    exact Prep.restrict_bound (ZFC.models_zf_l Z) (fun x xa => (anti.1 x xa).1)
      (P.early_size ok gch hart al)
  · have e := Z.1.eq_of_same_members α Λ eq
    subst α
    exact P.chain_condition ok hart tower gch

end Erdos739.Direct
