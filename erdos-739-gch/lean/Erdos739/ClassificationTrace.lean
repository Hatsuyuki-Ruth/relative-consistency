module

public import Erdos739.RequestDecision

@[expose] public section

/-! # Lemma 6. Reading the three coordinates of a history

The sequence K stores triples of a condition, a labelling and a
decision bound. The first two projections commute with restriction
to earlier slots. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start bound R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' : M.Domain}

set_predicate Record / record_m (K i p π γ) in M :=
  ⟪∃ t, entry_sat_l(i,t,K) ∧ Prep.Triple(t,p,π,γ)⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate Views / views_m[𝒞] (K F G) in M using I :=
  ⟪relationSet(F) ∧ relationSet(G) ∧
    (∀ i p, entry_sat_l(i,p,F) ↔ ∃ π γ, Record(K,i,p,π,γ)) ∧
    ∀ i π, entry_sat_l(i,π,G) ↔ ∃ p γ, Record(K,i,p,π,γ)⟫

end

theorem Record.unique (fn : M.IsSetFunction (pairs Z) K)
    (a : Record K i p π γ) (b : Record K i p' π' γ') : p = p' ∧ π = π' ∧ γ = γ' := by
  obtain ⟨t,it,code⟩ := a
  obtain ⟨u,iu,other⟩ := b
  have e := fn.2 i t u it iu
  subst u
  exact code.unique other

theorem Record.index (seq : M.IsSequenceOfLength (pairs Z) K β)
    (a : Record K i p π γ) : M.mem i β := by
  obtain ⟨t,it,_⟩ := a
  exact (seq.2.2 i).mpr ⟨t,it⟩

theorem Record.restrict (rest : M.IsRestrictionOf (pairs Z) K' K i) :
    Record K' j p π γ ↔ M.mem j i ∧ Record K j p π γ := by
  constructor
  · rintro ⟨t,jt,code⟩
    obtain ⟨ji,e⟩ := (rest.2 j t).mp jt
    exact ⟨ji,t,e,code⟩
  · rintro ⟨ji,t,jt,code⟩
    exact ⟨t,(rest.2 j t).mpr ⟨ji,jt⟩,code⟩

theorem Views.restrict (v : Views (pairs Z) K F G) (u : Views (pairs Z) K' F' G')
    (rest : M.IsRestrictionOf (pairs Z) K' K i) :
    M.IsRestrictionOf (pairs Z) F' F i ∧ M.IsRestrictionOf (pairs Z) G' G i := by
  refine ⟨⟨u.1,fun j p => (u.2.2.1 j p).trans ?_⟩,⟨u.2.1,fun j π => (u.2.2.2 j π).trans ?_⟩⟩
  · constructor
    · rintro ⟨π,γ,r⟩
      obtain ⟨ji,row⟩ := (Record.restrict rest).mp r
      exact ⟨ji,(v.2.2.1 j p).mpr ⟨π,γ,row⟩⟩
    · rintro ⟨ji,jp⟩
      obtain ⟨π,γ,row⟩ := (v.2.2.1 j p).mp jp
      exact ⟨π,γ,(Record.restrict rest).mpr ⟨ji,row⟩⟩
  · constructor
    · rintro ⟨p,γ,r⟩
      obtain ⟨ji,row⟩ := (Record.restrict rest).mp r
      exact ⟨ji,(v.2.2.2 j π).mpr ⟨p,γ,row⟩⟩
    · rintro ⟨ji,jp⟩
      obtain ⟨p,γ,row⟩ := (v.2.2.2 j π).mp jp
      exact ⟨p,γ,(Record.restrict rest).mpr ⟨ji,row⟩⟩

theorem Before.restrict (rest : M.IsRestrictionOf (pairs Z) G' G i) :
    Before G' i x y ↔ Before G i x y := by
  constructor
  · rintro ⟨j,ji,π,jp,xy⟩
    exact ⟨j,ji,π,((rest.2 j π).mp jp).2,xy⟩
  · rintro ⟨j,ji,π,jp,xy⟩
    exact ⟨j,ji,π,(rest.2 j π).mpr ⟨ji,jp⟩,xy⟩

structure Trace (Z : M.Models ZFC) (K β : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) K β
  total : ∀ i, M.mem i β → ∃ p π γ, Record K i p π γ

namespace Trace
variable (h : Trace Z K β)
include h

theorem project : ∃ F G, Views (pairs Z) K F G ∧
    M.IsSequenceOfLength (pairs Z) F β ∧ M.IsSequenceOfLength (pairs Z) G β := by
  have zf := ZFC.models_zf_l Z
  have fn := h.seq.2.1
  obtainₛ X, _im, F, ff, pf :=
    ⟪i ∈ β ↦ p | ∃ π γ, Record(K,i,p,π,γ)⟫ using (pairs Z)
  case total => exact h.total
  case unique =>
    rintro _ _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩
    exact (Record.unique fn a b).1
  obtainₛ Y, _im', G, gf, pg :=
    ⟪i ∈ β ↦ π | ∃ p γ, Record(K,i,p,π,γ)⟫ using (pairs Z)
  case total =>
    intro i ib
    obtain ⟨p,π,γ,e⟩ := h.total i ib
    exact ⟨π,p,γ,e⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩
    exact (Record.unique fn a b).2.1
  refine ⟨F,G,⟨ff.1.1,gf.1.1,?_,?_⟩,⟨h.seq.1,ff.1,ff.2.1⟩,h.seq.1,gf.1,gf.2.1⟩
  · intro i p
    refine (pf i p).trans ⟨And.right,?_⟩
    rintro ⟨π,γ,e⟩
    exact ⟨Record.index h.seq e,π,γ,e⟩
  · intro i π
    refine (pg i π).trans ⟨And.right,?_⟩
    rintro ⟨p,γ,e⟩
    exact ⟨Record.index h.seq e,p,γ,e⟩

/-- At most one bound per slot is used, even in nonstandard histories. -/
theorem bounds : ∃ X, M.CardinalLessOrEqual (pairs Z) X β ∧
    ∀ i p π γ, Record K i p π γ → M.mem γ X := by
  have zf := ZFC.models_zf_l Z
  obtainₛ X, im, f, fn, read := ⟪i ∈ β ↦ γ | ∃ p π, Record(K,i,p,π,γ)⟫ using (pairs Z)
  case total =>
    intro i ib
    obtain ⟨p,π,γ,e⟩ := h.total i ib
    exact ⟨γ,p,π,e⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩
    exact (Record.unique h.seq.2.1 a b).2.2
  refine ⟨X,ZFC.surjection_bound_l (pairs Z) Z fn ?_,fun i p π γ e =>
    (im γ).mpr ⟨i,Record.index h.seq e,p,π,e⟩⟩
  intro v vx
  obtain ⟨i,ib,e⟩ := (im v).mp vx
  exact ⟨i,ib,(read i v).mpr ⟨ib,e⟩⟩

end Trace

end Erdos739.Direct.Classification
