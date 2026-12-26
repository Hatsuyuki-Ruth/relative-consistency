module

public import Erdos739.QLimit

@[expose] public section

/-!
# Section 3. Bounded colourings, extension and persistence

The induction and the maximal chains at limits are internal to the
model. The assignment stays fixed throughout the induction, including
tests that end strictly beyond the segment being coloured.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}

theorem constant (Z : M.Models ZF) (I : 𝒞.Interpretation M) (hw : M.IsOmega ω)
    (A D α : M.Domain) :
    ∃ f, M.IsSetFunctionFromTo I f α ω ∧ FiniteTests I ω f α A D := by
  obtain ⟨e,_,ew⟩ := hw.1.1
  obtain ⟨n,s,nw⟩ := hw.1.2 e ew
  obtainₛ f, fn, read := ⟪x ∈ α ↦ c ∈ ω | c = e⟫ using I
  exact ⟨f,fn,fun _ _ _ => ⟨n,nw,fun x _ _ c xc =>
    ((read x c).mp xc).2.symm ▸ s.predecessor_mem⟩⟩

theorem solution_empty (Z : M.Models ZF) (I : 𝒞.Interpretation M) (hw : M.IsOmega ω)
    (A D : M.Domain) (empty : ∀ x, ¬ M.mem x α) : Solution I ω A D α := by
  obtain ⟨f,fn,fin⟩ := constant Z I hw A D α
  exact ⟨f,fn,fun x _ _ ⟨_,xc,_⟩ => empty x (fn.input_mem_of_pairMember xc),fin⟩

theorem solution_successor (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
    (h : p.Valid I ω θ L) (ob : M.IsOrdinal β) (s : M.SuccessorOf β α)
    (sol : Solution I ω p.graph p.records α) : Solution I ω p.graph p.records β := by
  have k := ZF.modelsKP Z
  have ab := s.predecessor_mem
  have supply : Supply I ω p.graph p.records α β := by
    obtain ⟨c,fn,fin⟩ := constant Z I params.omega p.graph p.records β
    refine ⟨c,fn,?_,fin⟩
    rintro x y nx edge ⟨_,_,yc⟩
    have yb := fn.input_mem_of_pairMember yc
    have xy := (h.ladders.1 x y edge).2.1
    rcases (s y).mp yb with ya | eq
    · exact nx ((ob.mem ab).transitive y ya x xy)
    · exact nx (Z.1.eq_of_same_members y α eq ▸ xy)
  obtain ⟨e,_,ew⟩ := params.omega.1.1
  obtain ⟨f,old⟩ := sol
  obtain ⟨F,good,_⟩ := extend_good Z params h (ob.mem ab) ob (ob.transitive α ab) old supply
    ew (d := β) (fun bb => (KP.mem_irrefl_d k β bb).elim)
  exact ⟨F,good⟩

variable {Z : M.Models ZFC} (params : Prep.Parameters (pairs Z) ω θ L E)
  (h : p.Valid (pairs Z) ω θ L)
include params h

/-- Induct up to any cut β, using the same collection of tests at every
stage. At a limit the guide is available since the final length is a
successor and hence the cut strictly precedes it. -/
theorem segment (ob : M.IsOrdinal β) (br : M.MemberSubset β p.length) :
    Solution (pairs Z) ω p.graph p.records β := by
  let J := pairs Z
  have zf := ZFC.models_zf_l Z
  have k := ZF.modelsKP zf
  let P (a : M.Domain) := M.MemberSubset a p.length → Solution J ω p.graph p.records a
  suffices proof : P β from proof br
  apply ob.induction P
  · obtainₛ W, read := ⟪a ∈ β | ¬ (a ⊆ p.length → Solution(ω,p.graph,p.records,a))⟫ using J
    exact ⟨W,read⟩
  intro a oa ih ar
  have prev x (xa : M.mem x a) := ih x xa (fun t tx => ar t (oa.transitive x xa t tx))
  rcases oa.classify Z.1 with empty | ⟨x,_,s⟩ | lim
  · exact solution_empty zf J params.omega _ _ empty
  · exact solution_successor zf params h oa s (prev x s.predecessor_mem)
  have lt : M.mem a p.length := by
    rcases KP.ordinal_trichotomy_l k oa (params.lambda.1.mem h.1) with eq | lt | gt
    · obtain ⟨v,s⟩ := h.2.1
      subst a
      exact (KP.mem_irrefl_d k p.length (succ_lt zf lim s.predecessor_mem s)).elim
    · exact lt
    · exact (KP.mem_irrefl_d k p.length (ar _ gt)).elim
  obtain ⟨R,S,guide⟩ := h.guide params lt lim
  exact solution_of_guide params h Z guide prev

/-- Lemma 3(i). Full proper colourings with finite image on every test. -/
theorem lemmaThree_i : BoundedColourings (pairs Z) ω p.graph p.records p.length := by
  have o := params.lambda.1.mem h.1
  exact ⟨segment params h o (fun _ => id),
    fun β br => segment params h (o.mem br) (o.transitive β br)⟩

/-- Lemma 3(ii). The old colouring may give both ends of an old edge the same colour.
The optional prescription can be omitted by choosing d = β. -/
theorem lemmaThree_ii (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (ab : M.MemberSubset α β) (br : M.MemberSubset β p.length)
    (fn : M.IsSetFunctionFromTo (pairs Z) f α ω)
    (om : OmitsTests (pairs Z) ω E f α p.graph p.records)
    (ew : M.mem e ω) (free : M.mem d β → ¬ Exceptional (pairs Z) p.graph α d) :
    ∃ F, M.IsSetFunctionFromTo (pairs Z) F β ω ∧ M.IsRestrictionOf (pairs Z) f F α ∧
      ProperNew (pairs Z) p.graph α F ∧ OmitsTests (pairs Z) ω E F β p.graph p.records ∧
      (M.mem d β → ¬ M.mem d α → M.PairMember (pairs Z) d e F) :=
  lemmaThree_ii_of_i (ZFC.models_zf_l Z) params h (lemmaThree_i params h)
    oa ob ab br fn om ew free

/-- Combined form used when lengthening a condition with columns. Check
only the old records, extend the graph, then extend the column. -/
theorem extend_column (h' : q.Valid (pairs Z) ω θ L) (le : q.Extends (pairs Z) p)
    (fn : M.IsSetFunctionFromTo (pairs Z) f p.length ω)
    (old : OmitsRecords (pairs Z) ω E f p.length p.records) :
    ∃ F, M.IsSetFunctionFromTo (pairs Z) F q.length ω ∧
      M.IsRestrictionOf (pairs Z) f F p.length ∧ ProperNew (pairs Z) q.graph p.length F ∧
      OmitsTests (pairs Z) ω E F q.length q.graph q.records := by
  have k := ZF.modelsKP (ZFC.models_zf_l Z)
  have op := params.lambda.1.mem h.1
  have oq := params.lambda.1.mem h'.1
  obtain ⟨v,s⟩ := h.2.1
  have om := (lemmaThree_iii params h h' le op s (fun _ => id) fn).mpr
    ((h.omits_iff params op s fn).mpr old)
  obtain ⟨e,_,ew⟩ := params.omega.1.1
  obtain ⟨F,hf,rest,proper,omit',_⟩ := lemmaThree_ii params h' op oq le.1 (fun _ => id) fn om
    ew (d := q.length) (fun qq => (KP.mem_irrefl_d k q.length qq).elim)
  exact ⟨F,hf,rest,proper,omit'⟩

end Erdos739.Q
