module

public import Erdos739.DirectProjection

@[expose] public section

/-! # Reading equation (4) in the earlier forcing -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {C S π Λ : M.Domain}

/-- A condition is in the cone below ξ exactly when
it extends the restriction to ξ. -/
theorem State.cone_iff (cut : p.Cut I ξ q) (hq : q.Valid I d H ξ)
    (rv : r.Code v) : p.Cone I ξ v ↔ r.Extends I q := by
  constructor
  · rintro ⟨σ,F,S,G,K,T,code,le,rest⟩
    have eq := rv.unique (q := ⟨⟨σ,F,S,G⟩,K,T⟩) code
    subst r
    refine ⟨?_,fun i f hf => ?_⟩
    · rw [← cut.1]
      exact le
    · obtain ⟨g,ig,fg⟩ := rest i (hq.idx hf) f ((cut.2.2 i f).mp hf).2
      exact ⟨g,ig,cut.1 ▸ fg⟩
  · intro le
    refine ⟨_,_,_,_,_,_,rv,?_,fun i hi f hf => ?_⟩
    · exact show r.graph.Extends I p.graph from cut.1.symm ▸ le.1
    · obtain ⟨g,ig,fg⟩ := le.2 i f ((cut.2.2 i f).mpr ⟨hi,hf⟩)
      exact ⟨g,ig,cut.1.symm ▸ fg⟩

theorem Stage.cone_iff (P : Stage (pairs Z) d H ξ C S) (ok : d.Valid Z)
    (cut : p.Cut (pairs Z) ξ q) (hq : q.Valid (pairs Z) d H ξ) (qa : q.Code a) :
    Below_d M C S d.z v a ↔ M.mem v C ∧ v ≠ d.z ∧ p.Cone (pairs Z) ξ v := by
  constructor
  · intro va
    obtain ⟨_,rv,_⟩ := P.unpack va.1 va.2.1
    exact ⟨va.1,va.2.1,(State.cone_iff cut hq rv).mpr (P.le ok rv qa va.2.2)⟩
  · rintro ⟨vc,vn,cone⟩
    obtain ⟨_,rv,hr⟩ := P.unpack vc vn
    exact P.below ok rv hr qa hq ((State.cone_iff cut hq rv).mp cone)

/-- Equation (4) holds at the actual restricted condition. -/
theorem Stage.equation_four (O : Stage (pairs Z) d H α B R)
    (P : Stage (pairs Z) d H ξ C S) (ok : d.Valid Z)
    (map : CutMap (pairs Z) B C d.z ξ π) (slot : AtStage H ξ C S) (name : Entry_d M ξ τ d.N)
    (ua : Entry_d M u a π) (pu : p.Code u) (col : Entry_d M ξ f p.table)
    (edge : Entry_d M x y p.graph.graph) (same : SameValue (pairs Z) f x y) :
    Dense_d M C S d.z (AgreesAt C S d.z d.b τ x y) a := by
  obtain ⟨ub,un,ac,an,rest⟩ := (map u a).mp ua
  obtain ⟨r,ru,hr⟩ := O.unpack ub un
  have eq := ru.unique pu
  subst r
  obtain ⟨q,qa,hq⟩ := P.unpack ac an
  have cut := (restricts_iff pu qa).mp rest
  intro v va
  obtain ⟨vc,vn,cone⟩ := (P.cone_iff ok cut hq qa).mp va
  exact hr.rule ξ f col x y edge same C S τ slot name v vc vn cone

/-- Conversely, the density requirement at each actual prefix suffices
for the raw rule. Prefix legality and membership are supplied here
explicitly, as in the recursive definition in the paper. -/
theorem State.respects_of_decisions (tower : Tower Z d Λ H) (ok : d.Valid Z)
    (forced : ∀ i f, Entry_d M i f p.table →
      ∀ x y, Entry_d M x y p.graph.graph → SameValue (pairs Z) f x y →
      ∀ C S τ, AtStage H i C S → Entry_d M i τ d.N →
        ∃ q : State M, q.Valid (pairs Z) d H i ∧ p.Cut (pairs Z) i q ∧
          ∃ a, q.Code a ∧ Dense_d M C S d.z (AgreesAt C S d.z d.b τ x y) a) :
    p.Respects (pairs Z) d H := by
  intro i f col x y edge same C S τ stage name v vc vn cone
  obtain ⟨q,hq,cut,a,qa,dense⟩ := forced i f col x y edge same C S τ stage name
  exact dense v (((tower.sound stage).cone_iff ok cut hq qa).mpr ⟨vc,vn,cone⟩)

/-- In a generic containing the prefix, the two values of the earlier
name agree. A common ground value can be decided later in the filter. -/
theorem Stage.generic_equality (O : Stage (pairs Z) d H α B R)
    (P : Stage (pairs Z) d H ξ C S) (ok : d.Valid Z)
    (map : CutMap (pairs Z) B C d.z ξ π) (slot : AtStage H ξ C S) (name : Entry_d M ξ τ d.N)
    (ua : Entry_d M u a π) (pu : p.Code u) (col : Entry_d M ξ f p.table)
    (edge : Entry_d M x y p.graph.graph) (same : SameValue (pairs Z) f x y)
    {G : M.Domain → Prop} (gen : Generic_d M C S d.z G) (ha : G a) (hb : G d.b)
    {g : Name_quot_l M C S d.z G} (val : Qval_d M C S d.z G τ g) :
    ∃ k, ∃ w, G w ∧ Nentry_d C S d.z d.b τ x k w ∧ Nentry_d C S d.z d.b τ y k w ∧
      ∀ j : M.Domain → Name_quot_l M C S d.z G,
        (∀ a t, Check_d M d.b a t → Qval_d M C S d.z G t (j a)) →
          Entry_d (extension_l M (ZFC.models_zf_l Z) C S d.z G) (j x) (j k) g ∧
          Entry_d (extension_l M (ZFC.models_zf_l Z) C S d.z G) (j y) (j k) g := by
  have zf := ZFC.models_zf_l Z
  have dense := O.equation_four P ok map slot name ua pu col edge same
  obtainₛ D, spec := ⟪w ∈ C | AgreesAt(C,S,d.z,d.b,τ,x,y,w)⟫
  have meet : Dense_d M C S d.z (fun w => M.mem w D) a := by
    intro t ta
    obtain ⟨w,wt,eq⟩ := dense t ta
    exact ⟨w,wt,(spec w).mpr ⟨wt.1,eq⟩⟩
  obtain ⟨w,gw,wd⟩ := gen.meets a ha D meet
  obtain ⟨_,k,xk,yk⟩ := (spec w).mp wd
  refine ⟨k,w,gw,xk,yk,fun j checks => ?_⟩
  have truth := nentry_truth_l zf P.order gen hb val j checks
  exact ⟨(truth x k).mp ⟨w,gw,xk⟩,(truth y k).mp ⟨w,gw,yk⟩⟩

end Erdos739.Direct
