module

public import Erdos739.ColumnSlots

@[expose] public section

/-! # From column decisions to the witness predicates of §§5–7

The table attached to a label records the unique name at that column.
Thus equations (5)–(7) can be read either on a condition itself or
through the slot table used by the final matching argument. -/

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
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}

theorem Indexed.witness_iff (h : Indexed Z B z N π slots)
    (names : M.IsSetFunction (pairs Z) N) (pb : M.mem p B) (pn : p ≠ z) :
    r.Witness (pairs Z) B R z b τ P L slots t p ↔
      Evidence (pairs Z) B R z b τ P L N π r.d r.s r.w r.k t p := by
  constructor
  · rintro ⟨value,⟨a,f,al,af,pref,all⟩,answers⟩
    refine ⟨value,⟨a,al,f,af,pref,?_⟩,?_⟩
    · intro ξ j e c jc
      obtain ⟨F,σ,slot,_,tab⟩ := h.total e
      exact (tab.occurs pb pn).mp (all j F σ slot c jc)
    · intro ξ j e jd σ k name jk
      obtain ⟨F,ρ,slot,n,_⟩ := h.total e
      have eq := names.2 ξ ρ σ n name
      subst ρ
      exact answers j F σ slot jd k jk
  · rintro ⟨value,⟨a,al,f,af,pref,all⟩,answers⟩
    refine ⟨value,⟨a,f,al,af,pref,?_⟩,?_⟩
    · intro j F σ slot c jc
      obtain ⟨ξ,e,_,tab⟩ := h.read slot
      exact (tab.occurs pb pn).mpr (all ξ j e c jc)
    · intro j F σ slot jd k jk
      obtain ⟨ξ,e,name,_⟩ := h.read slot
      exact answers ξ j e jd σ k name jk

theorem Partition.negativeBound (h : Partition Z setup B R b τ P S α start root γ π tags)
    (idx : Indexed Z B setup.z setup.N π slots) (names : M.IsSetFunction (pairs Z) setup.N) :
    NegativeBound (pairs Z) B R setup.z b τ P setup.L setup.θ S slots tags root γ := by
  intro r valid neg v vr t l occ wit
  exact h.negative r valid neg v vr t l occ ((idx.witness_iff names vr.1 vr.2.1).mp wit)

end Erdos739.Direct.Classification
