module

public import Erdos739.PrepSmall

@[expose] public section

/-!
# Information retained when thinning below a bound β

The pattern contains the height, the set of entire profile rows, the
part of the profile table below β, the entire diamond component, the
distinguished row, the colour and the answer prefix.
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

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate WholeRows / wholeRows_m[𝒞] (R A F d E) in M using I :=
  ⟪∀ y, y ∈ R ↔ ∃ x ∈ A, RowOf(F,x,y,d,E)⟫

set_predicate Root / root_m (P β F) in M :=
  ⟪∀ u, u ∈ P ↔ u ∈ F ∧ ∃ x ∈ β, ∃ j c, Triple(u,x,j,c)⟫

set_predicate Pattern / pattern_m[𝒞] (β E i d A F l D k t key) in M using I :=
  ⟪∃ R P g v w, kpair0_sat_l(key,v,w) ∧ Pack(v,d,R,P,l,D) ∧ Triple(w,g,k,t) ∧
    WholeRows(R,A,F,d,E) ∧ Root(P,β,F) ∧ RowOf(F,i,g,d,E)⟫

end

def HasPattern {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (β E i : M.Domain) (s : State M) (k t key : M.Domain) : Prop :=
  Pattern I β E i s.height s.support s.rows s.length s.guesses k t key

variable {β F A R P d g S i j k t key : M.Domain} {s u : State M}

theorem Root.read (root : Root P β F) (hi : M.mem i β) {c} :
    Cell P i j c ↔ Cell F i j c := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,((root v).mp hv).1,h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨v,(root v).mpr ⟨hv,i,hi,j,c,h⟩,h⟩

theorem row_family (zf : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (rect : Rectangle d A F E) :
    ∃ R, WholeRows I R A F d E ∧ ∃ f, M.IsSetFunctionFromTo I f A R ∧
      M.IsSetSurjectiveOnto I f A R := by
  obtainₛ Y, im, f, fn, gr := ⟪x ∈ A ↦ y | RowOf(F,x,y,d,E)⟫ using I
  case total =>
    intro x hx
    exact row_exists zf I rect.2.2.1 (rect.2.1 x hx) (fun _ _ h => (rect.bounds h).2)
  case unique => exact fun _ _ _ _ => RowOf.unique zf.1
  refine ⟨Y,im,f,fn,fun y hy => ?_⟩
  obtain ⟨x,hx,h⟩ := (im y).mp hy
  exact ⟨x,hx,(gr x y).mpr ⟨hx,h⟩⟩

theorem pattern_exists (β : M.Domain) (tag : Tagged (pairs Z) ω θ L E S i s k t) :
    ∃ key, HasPattern (pairs Z) β E i s k t key := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  let F := s.rows
  obtain ⟨U,allRows,_⟩ := row_family zf I tag.1.rect
  obtainₛ Q, cut := ⟪v ∈ F | ∃ x ∈ β, ∃ n c, Triple(v,x,n,c)⟫
  obtain ⟨g,hg⟩ := row_exists zf I tag.1.rect.2.2.1 (tag.1.rect.2.1 i tag.2.1)
    (fun _ _ h => (tag.1.rect.bounds h).2)
  let part : State M := ⟨s.height,U,Q,s.length,s.guesses⟩
  obtain ⟨v,hv⟩ := part.code_exists zf
  obtain ⟨w,hw⟩ := Triple.exists zf g k t
  obtain ⟨x,hx⟩ := I.total v w
  exact ⟨x,U,Q,g,v,w,hx,hv,hw,allRows,cut,hg⟩

/-- If the first support lies below δ, and the second support below δ
is bounded by β, equality of patterns at β gives the required pair. -/
theorem same_pattern {k' t' δ}
    (hu : u.Valid (pairs Z) ω θ L E)
    (left : M.MemberSubset s.support δ)
    (cut : ∀ x, M.mem x u.support → M.mem x δ → M.mem x β)
    (h : HasPattern (pairs Z) β E i s k t key)
    (h' : HasPattern (pairs Z) β E j u k' t' key) :
    k = k' ∧ t = t' ∧ Aligned s u ∧ SameRow s.rows i u.rows j := by
  obtain ⟨Y,Q,r,v,w,hx,hv,hw,allRows,root,row⟩ := h
  obtain ⟨Y',Q',r',v',w',hx',hv',hw',allRows',root',row'⟩ := h'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hx hx'
  obtain ⟨rfl,rfl,rfl⟩ := Triple.unique hw hw'
  have eq := State.Code.unique (p := ⟨s.height,Y,Q,s.length,s.guesses⟩)
    (q := ⟨u.height,Y',Q',u.length,u.guesses⟩) hv hv'
  have ed := congrArg State.height eq
  have el := congrArg State.length eq.symm
  have eg := congrArg State.guesses eq.symm
  have ey : Y = Y' := congrArg State.support eq
  have ep : Q = Q' := congrArg State.rows eq
  subst Y' Q'
  refine ⟨rfl,rfl,⟨ed.symm,el,eg,?_,?_⟩,
    fun n c => (row.2 n c).symm.trans (row'.2 n c)⟩
  · intro a ha ka n c
    have ab := cut a ka (left a ha)
    exact (root.read (j := n) (c := c) ab).symm.trans (root'.read ab)
  · intro a ha
    obtain ⟨f,hf⟩ := row_exists (ZFC.models_zf_l Z) (pairs Z) hu.rect.2.2.1
      (hu.rect.2.1 a ha) (fun _ _ h => (hu.rect.bounds h).2)
    obtain ⟨b,hb,bf⟩ := (allRows f).mp ((allRows' f).mpr ⟨a,ha,hf⟩)
    exact ⟨b,hb,fun n c => (bf.2 n c).symm.trans (hf.2 n c)⟩

end Erdos739.Prep
