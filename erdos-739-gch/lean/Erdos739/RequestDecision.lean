module

public import Erdos739.LabelUnion
public import Erdos739.FusionRecursion

@[expose] public section

/-! # Lemma 6. A single classification decision

The bound is phrased directly in terms of extensions with witnessed
entries. The value L in the last coordinate marks a positive decision.
Any smaller value bounds the labels at all later witnesses. -/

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

set_predicate ColumnValue / columnValue_m (p ξ t c) in M :=
  ⟪∃ a K T f, Prep.Triple(p,a,K,T) ∧ entry_sat_l(ξ,f,T) ∧ entry_sat_l(t,c,f)⟫

section
variable (I : 𝒞.Interpretation M)

/-- The same profile is required at all columns in (6). -/
set_predicate Evidence / evidence_m[𝒞] (B R z b τ P L N π d s w k t p) in M using I :=
  ⟪nentry_sat_l(B,R,z,b,τ,t,k,p) ∧
    (∃ a ∈ L, ∃ f, entry_sat_l(a,f,P) ∧
      (∃ δ, Formula.satisfies_isSuccessor_iff(δ,d) ∧ Formula.satisfies_isRestriction_iff(s,f,δ)) ∧
      ∀ ξ j, entry_sat_l(ξ,j,π) → ∀ c, entry_sat_l(j,c,f) → ColumnValue(p,ξ,t,c)) ∧
    ∀ ξ j, entry_sat_l(ξ,j,π) → j ∈ d → ∀ σ h, entry_sat_l(ξ,σ,N) → entry_sat_l(j,h,w) →
      nentry_sat_l(B,R,z,b,σ,t,h,p)⟫

set_predicate High / high_m[𝒞] (B R z b τ P L N S π d s w k p γ) in M using I :=
  ⟪∃ v t l, below_sat_l(B,R,z,v,p) ∧ Occurs(S,v,t,l) ∧ γ ∈ l ∧
    Evidence(B,R,z,b,τ,P,L,N,π,d,s,w,k,t,v)⟫

/-- Each slot holds at most one request. Vacant slots may be assigned
a trivial bound. -/
set_predicate Decision / decision_m[𝒞] (B R z b τ P L θ N S α J U i p π γ) in M using I :=
  ⟪(γ ∈ L ∧ ∀ d s w k, Allocated(J,U,d,s,w,k,i) → ¬ High(B,R,z,b,τ,P,L,N,S,π,d,s,w,k,p,γ)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(γ,L) ∧
      ∀ d s w k, Allocated(J,U,d,s,w,k,i) → ∀ v σ c,
        below_sat_l(B,R,z,v,p) → Labelling(α,θ,σ) → AddsAbove(π,σ,i) → c ∈ L →
        High(B,R,z,b,τ,P,L,N,S,σ,d,s,w,k,v,c))⟫

end

theorem Evidence.restrict (ev : Evidence (pairs Z) B R z b τ P L N σ d s w k t p)
    (keep : ∀ x y, Entry_d M x y π → Entry_d M x y σ) :
    Evidence (pairs Z) B R z b τ P L N π d s w k t p := by
  obtain ⟨value,⟨a,al,f,hf,pref,all⟩,answers⟩ := ev
  exact ⟨value,⟨a,al,f,hf,pref,fun ξ j e => all ξ j (keep ξ j e)⟩,
    fun ξ j e => answers ξ j (keep ξ j e)⟩

theorem decide (tt : Timetable (pairs Z) P L θ J U) (O : Cond_order_d M B R z)
    (label : Labelling (pairs Z) α θ π) (pb : M.mem p B) (pn : p ≠ z)
    (b τ N S i : M.Domain) :
    ∃ v σ γ, Below_d M B R z v p ∧ Labelling (pairs Z) α θ σ ∧ AddsAbove π σ i ∧
      Decision (pairs Z) B R z b τ P L θ N S α J U i v σ γ := by
  by_cases neg : ∃ v σ γ, Below_d M B R z v p ∧ Labelling (pairs Z) α θ σ ∧
      AddsAbove π σ i ∧ M.mem γ L ∧
      ∀ d s w k, Allocated (pairs Z) J U d s w k i →
        ¬ High (pairs Z) B R z b τ P L N S σ d s w k v γ
  · obtain ⟨v,σ,γ,vp,h,a,small,avoid⟩ := neg
    exact ⟨v,σ,γ,vp,h,a,.inl ⟨small,avoid⟩⟩
  refine ⟨p,π,L,below_refl_l O pb pn,label,AddsAbove.refl _ _,.inr ⟨rfl,?_⟩⟩
  intro d s w k ticket v σ c vp legal above cl
  apply Classical.byContradiction
  intro no
  refine neg ⟨v,σ,c,vp,legal,above,cl,?_⟩
  intro d' s' w' k' alt
  have eq := tt.decode (r := ⟨d,s,w,k⟩) (q := ⟨d',s',w',k'⟩) ticket alt
  cases eq
  exact no

end Erdos739.Direct.Classification
