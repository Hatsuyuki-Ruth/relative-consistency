module

public import Erdos739.LemmaSix

@[expose] public section

/-! # Expressing the final choice of answers and colour in the model

All the requested witnesses refer to a single condition for the profile.
Quantifying over the four fields of a request suffices to express the
host-level predicate `Realized` by a ground formula. -/

namespace Erdos739.Direct
open Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}
variable {Λ ρ W₀ : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Expected / expected_m[𝒞] (P L θ f u d s w k) in M using I :=
  ⟪(d ∈ θ ∧ k ∈ θ ∧
    (∃ a g, a ∈ L ∧ pairIn(a,g,P) ∧ ∃ δ,
      Formula.satisfies_isSuccessor_iff(δ,d) ∧ Formula.satisfies_isRestriction_iff(s,g,δ)) ∧
    functionFromTo(w,d,θ)) ∧ FirstSplit(f,s,d) ∧ AgreeBelow(u,w,d)⟫

set_predicate Result / result_m[𝒞]
    (B R z b τ T S P L θ slots tags J H root γ y f u k) in M using I :=
  ⟪∃ p, below_sat_l(B,R,z,p,root) ∧ Occurs(S,p,y,γ) ∧ nentry_sat_l(B,R,z,b,τ,y,k,p) ∧
    (∀ j F σ, (∃ t, pairIn(j,t,slots) ∧ kpair0_sat_l(t,F,σ)) →
      (∀ c, pairIn(j,c,f) → Occurs(F,p,y,c)) ∧
        ∀ l, pairIn(j,l,u) → nentry_sat_l(B,R,z,b,σ,y,l,p)) ∧
    ∀ d s w h, Expected(P,L,θ,f,u,d,s,w,h) →
      ∀ m ∈ θ, (∃ X Y W, pairIn(d,X,tags) ∧ pairIn(s,Y,X) ∧ pairIn(w,W,Y) ∧ pairIn(h,m,W)) →
        ∀ i ∈ θ, d ∈ i → Scheduled(J,H,i,f,u,m) →
          ∃ t, Occurs(T,p,t,y) ∧ nentry_sat_l(B,R,z,b,τ,t,h,p)⟫

set_predicate Outcome / outcome_m[𝒞]
    (B R z b τ T S P L θ slots tags J H root γ y a t) in M using I :=
  ⟪∃ f u k, pairIn(a,f,P) ∧ kpair0_sat_l(t,u,k) ∧ functionFromTo(u,θ,θ) ∧ k ∈ θ ∧
    Result(B,R,z,b,τ,T,S,P,L,θ,slots,tags,J,H,root,γ,y,f,u,k)⟫

end

theorem result_iff :
    Result (pairs Z) B R z b τ T S P L θ slots tags J H root γ y f u k ↔
      Realized (pairs Z) B R z b τ T S P L θ slots tags J H root γ y f u k := by
  constructor
  · rintro ⟨p,pr,lab,val,entries,hit⟩
    exact ⟨p,pr,lab,val,entries,fun r valid elig => hit r.d r.s r.w r.k ⟨valid,elig⟩⟩
  · rintro ⟨p,pr,lab,val,entries,hit⟩
    exact ⟨p,pr,lab,val,entries,fun d s w h e => hit ⟨d,s,w,h⟩ e.1 e.2⟩

/-- An individual solution at the *same* y for each profile. -/
def PerProfile (I : 𝒞.Interpretation M)
    (B R z b τ T S P L θ slots tags J H root γ y : M.Domain) : Prop :=
  ∀ a, M.mem a L → ∀ f, M.PairMember I a f P →
    ∃ u k, M.IsSetFunctionFromTo I u θ θ ∧ M.mem k θ ∧
      Realized I B R z b τ T S P L θ slots tags J H root γ y f u k

end Erdos739.Direct
