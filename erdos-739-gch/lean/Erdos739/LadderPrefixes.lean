module

public import Erdos739.LadderEnumeration

@[expose] public section

/-! # Coherence of the recorded prefixes

At an accumulation point η, the indices of the tops strictly below η
form a nonzero limit ordinal i. Their graph lengths have supremum η.
The record inserted before step i therefore supplies exactly the
prefix demanded by the coherence rule. -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
  {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {setup : Setup M} {p q s h₀ : State M} {A A' : Q.State M}
  {α β γ ξ ζ η ρ ω θ L E B R H τ b T S P J D N K G F W X Y U V : M.Domain}
  {i j k a c f g u v l x y t e m n w d z π σ δ one old new : M.Domain}
  {root start tags slots Λ : M.Domain} {r r' : Request M}
variable {C₀ C₁ F₀ V₀ K₀ R₀ B₀ T₀ U₀ f₀ u₀ a₀ b₀ δ₀ flag : M.Domain}

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
  (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
  (dl : M.mem δ setup.L) (cut : ∀ x, M.mem x δ ↔ Reached F β x)
  (tops : ∀ x, M.mem x Y ↔ PreviousTop F β x)
include h all ok profiles dl cut tops

theorem accumulation (ed : M.mem η δ) (acc : Oc_acc_d Y η) :
    ∃ i, M.mem i β ∧ M.IsLimitOrdinal i ∧
      (∀ x, M.mem x η ↔ Reached F i x) ∧
      ∀ x, PreviousTop F i x ↔ M.mem x Y ∧ M.mem x η := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  have oe := (ok.params.lambda.1.mem dl).mem ed
  obtainₛ i,spec := ⟪j ∈ β | ∃ t ∈ η, ∃ ρ G P D K V, Prior(F,j,t,ρ,G,P,D,K,V)⟫
  have sub : M.MemberSubset i β := fun j ji => ((spec j).mp ji).1
  have ix {j t A K V} (out : At F j t A K V) : M.mem j i ↔ M.mem t η := by
    refine ⟨?_,fun te => (spec j).mpr ⟨h.index out,t,te,_,_,_,_,_,_,out⟩⟩
    intro ji
    obtain ⟨_,x,xe,ρ,G,Y₀,D₀,K₀,V₀,e⟩ := (spec j).mp ji
    have eq := (At.unique h.1.2.1 (A := ⟨ρ,G,Y₀,D₀⟩) e out).1
    exact eq ▸ xe
  have oi : M.IsOrdinal i := by
    refine KP.ordinal_of_transitive_l kp ?_ (fun j ji => h.1.1.mem (sub j ji))
    intro j ji k kj
    obtain ⟨t,_,_,_,out⟩ := h.at_index (sub j ji)
    obtain ⟨x,_,_,_,prev⟩ := h.at_index (h.1.1.transitive j (sub j ji) k kj)
    exact (ix prev).mpr (oe.transitive t ((ix out).mp ji) x
      ((h.increasing all ok profiles prev out).mpr kj))
  have later x (xe : M.mem x η) :
      ∃ j t A K V, M.mem j i ∧ At F j t A K V ∧ M.mem x t := by
    obtain ⟨t,te,xt,ty⟩ := acc.2 x xe
    obtain ⟨j,_,ρ,G,Y₀,D₀,K,V,e⟩ := (tops t).mp ty
    have out : At F j t ⟨ρ,G,Y₀,D₀⟩ K V := e
    exact ⟨j,t,_,_,_,(ix out).mpr te,out,xt⟩
  have lim : M.IsLimitOrdinal i := by
    obtain ⟨x,xe⟩ := (acc.limit_l oe).2.1
    obtain ⟨j,_,_,_,_,ji,_⟩ := later x xe
    refine ⟨oi,⟨j,ji⟩,fun k ki => ?_⟩
    obtain ⟨y,_,_,_,prev⟩ := h.at_index (sub k ki)
    obtain ⟨l,t,_,_,_,li,out,yt⟩ := later y ((ix prev).mp ki)
    exact ⟨l,li,(h.increasing all ok profiles prev out).mp yt⟩
  have bound {j t A K V} (ji : M.mem j i) (prev : At F j t A K V) :
      M.MemberSubset A.length η := by
    obtain ⟨k,ki,jk⟩ := lim.2.2 j ji
    obtain ⟨y,_,_,_,out⟩ := h.at_index (sub k ki)
    exact fun x xa => oe.transitive y ((ix out).mp ki) x
      (h.before all ok profiles prev out jk x xa)
  have ib : M.mem i β := by
    obtain ⟨j,jb,t,ρ,G,Y₀,D₀,K,V,e,er⟩ := (cut η).mp ed
    have out : At F j t ⟨ρ,G,Y₀,D₀⟩ K V := e
    have no (ji : M.mem j i) := KP.mem_irrefl_d kp η (bound ji out η er)
    rcases KP.ordinal_trichotomy_l kp oi h.1.1 with eq | lt | gt
    · exact (no (eq.symm ▸ jb)).elim
    · exact lt
    · exact (no (oi.transitive β gt j jb)).elim
  refine ⟨i,ib,lim,?_,?_⟩
  · intro x
    constructor
    · intro xe
      obtain ⟨j,t,A,K,V,ji,out,xt⟩ := later x xe
      have oa := ok.params.lambda.1.mem (h.legal all ok profiles out).1.1
      exact ⟨j,ji,t,_,_,_,_,K,V,out,oa.transitive t (h.top_mem all ok profiles out) x xt⟩
    · rintro ⟨j,ji,t,ρ,G,Y₀,D₀,K,V,e,xr⟩
      exact bound (A := ⟨ρ,G,Y₀,D₀⟩) ji e x xr
  · intro x
    constructor
    · rintro ⟨j,ji,ρ,G,Y₀,D₀,K,V,e⟩
      exact ⟨(tops x).mpr ⟨j,sub j ji,_,_,_,_,K,V,e⟩,(ix (A := ⟨ρ,G,Y₀,D₀⟩) e).mp ji⟩
    · rintro ⟨xy,xe⟩
      obtain ⟨j,_,ρ,G,Y₀,D₀,K,V,e⟩ := (tops x).mp xy
      exact ⟨j,(ix (A := ⟨ρ,G,Y₀,D₀⟩) e).mpr xe,_,_,_,_,K,V,e⟩

theorem prefixes (keep : ∀ i t A K V, At F i t A K V →
    ∀ η, M.mem η A.length → ∀ x, Entry_d M x η G ↔ Entry_d M x η A.records) :
    Q.Prefixes (pairs Z) G δ Y := by
  intro η ed acc
  obtain ⟨i,ib,lim,ce,below⟩ := h.accumulation all ok profiles dl cut tops ed acc
  obtain ⟨t,A,K,V,out⟩ := h.at_index ib
  obtain ⟨v,va,cv,rec'⟩ := h.record out (.inl rfl) lim
  have eq := Z.1.eq_of_same_members v η fun x => (cv x).trans (ce x).symm
  subst v
  exact fun x => (keep i t A K V out η va x).trans ((rec' x).trans (below x))

end History

end Erdos739.Direct.Ladder
