module

public import Erdos739.LadderAnswer

@[expose] public section

/-! # The simultaneous histories at a cut of the common ladder

Index by full pairs (profile, answer function) in the ground model.
The dependence invariant identifies the columns on matching prefixes.
No cardinal bound on this redundant set of indices is needed. Only
one common support and one graph are used at each step. -/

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

set_predicate RowAt / rowAt_m (V f u T) in M :=
  ⟪∃ x, kpair0_sat_l(x,f,u) ∧ entry_sat_l(x,T,V)⟫

def Paths (Z : M.Models ZFC) (P θ X : M.Domain) : Prop :=
  ∀ x, M.mem x X ↔ ∃ f u, KPair_d M x f u ∧ (∃ a, Entry_d M a f P) ∧
    M.IsSetFunctionFromTo (pairs Z) u θ θ

theorem paths (rows : Rows (pairs Z) P L θ E) : ∃ X, Paths Z P θ X := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨F,ran⟩ := ZF.exists_range_of_setFunction zf (pairs Z) rows.1 rows.2.1
  obtain ⟨U,space⟩ := ZF.exists_functionSpace zf (pairs Z) θ θ
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct zf (pairs Z) F U
  refine ⟨X,fun x => (prod x).trans ⟨?_,?_⟩⟩
  · rintro ⟨f,hf,u,hu,code⟩
    exact ⟨f,u,code,(ran f).mp hf,(space u).mp hu⟩
  · rintro ⟨f,u,code,af,fn⟩
    exact ⟨f,(ran f).mpr af,u,(space u).mpr fn,code⟩

structure Layer (Z : M.Models ZFC) (setup : Setup M) (H α B R π root X i : M.Domain)
    (A : Q.State M) (K V : M.Domain) : Prop where
  fn : M.IsSetFunction (pairs Z) V
  dom : M.IsDomainOf (pairs Z) X V
  legal : ∀ {f u T}, RowAt V f u T → (State.mk A K T).Valid (pairs Z) setup H α
  below : ∀ {f u T}, RowAt V f u T →
    ∃ w, (State.mk A K T).Code w ∧ Below_d M B R setup.z w root
  dep : ∀ {f u T g v U ξ}, RowAt V f u T → RowAt V g v U →
    CopyAt (pairs Z) π i ξ f u g v → ∀ F, Entry_d M ξ F T ↔ Entry_d M ξ F U

theorem initial (O : Stage (pairs Z) setup H α B R)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (X i : M.Domain) :
    ∃ A K V, Layer Z setup H α B R π root X i A K V ∧ M.mem γ A.length ∧
      ∀ ξ j, Entry_d M ξ j π → M.mem ξ K := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨p,pr,gl,all⟩ := data.covers
  obtain ⟨q,qr,hq⟩ := O.unpack data.below.1 data.below.2.1
  have eq := qr.unique pr
  subst q
  obtainₛ Y,_im,V,fn,read := ⟪x ∈ X ↦ T | T = p.table⟫ using (pairs Z)
  have same {f u T} (row : RowAt V f u T) : T = p.table := by
    obtain ⟨x,_,xt⟩ := row
    exact ((read x T).mp xt).2
  refine ⟨p.graph,p.support,V,⟨fn.1,fn.2.1,?_,?_,?_⟩,gl,all⟩
  · intro f u T row
    rw [same row]
    exact hq
  · intro f u T row
    rw [same row]
    exact ⟨root,pr,below_refl_l O.order data.below.1 data.below.2.1⟩
  · intro f u T g v U ξ l r _ F
    rw [same l,same r]

namespace Layer
variable (h : Layer Z setup H α B R π root X i A K V)
include h

theorem row (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ) : ∃ T, RowAt V f u T := by
  obtain ⟨x,code⟩ := (pairs Z).total f u
  obtain ⟨T,xt⟩ := (h.dom x).mp ((all x).mpr ⟨f,u,code,⟨a,af⟩,hu⟩)
  exact ⟨T,x,code,xt⟩

theorem profile (all : Paths Z P setup.θ X) (row : RowAt V f u T) :
    (∃ a, Entry_d M a f P) ∧ M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ := by
  obtain ⟨x,code,xt⟩ := row
  obtain ⟨g,v,e,af,hu⟩ := (all x).mp ((h.dom x).mpr ⟨T,xt⟩)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code e
  exact ⟨af,hu⟩

theorem unique (a : RowAt V f u T) (b : RowAt V f u U) : T = U := by
  obtain ⟨x,c,e⟩ := a
  obtain ⟨y,d,g⟩ := b
  exact h.fn.2 x T U e (kpair_unique_l M Z.1 d c ▸ g)

end Layer

end Erdos739.Direct.Ladder
