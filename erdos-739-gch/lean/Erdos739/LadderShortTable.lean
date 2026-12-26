module

public import Erdos739.LadderAppend

@[expose] public section

/-! # The table at a shorter limit in (8) -/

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

section
variable (I : 𝒞.Interpretation M)

set_predicate ShortTable / shortTable_m[𝒞] (ω ρ δ F f u z K T) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(T) ∧ Formula.satisfies_isDomain_iff(K,T) ∧
    ∀ ξ g, entry_sat_l(ξ,g,T) ↔ ξ ∈ K ∧ Appended(ω,ρ,δ,F,f,u,ξ,z,g)⟫
end

variable (bd : Boundary Z setup α F β γ δ Y A K)
  (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (ok : setup.Valid Z) (ow : M.mem one setup.ω)
  (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
  (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)

include bd h ok all af hu in
theorem Boundary.short_table :
    ∃ T, ShortTable (pairs Z) setup.ω A.length δ F f u setup.z K T := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y',_im,T,fn,read := ⟪ξ ∈ K ↦ g |
    Appended(setup.ω,A.length,δ,F,f,u,ξ,setup.z,g)⟫ using (pairs Z)
  case total => exact fun _ xk => bd.append h all af hu xk ok.zero_mem
  case unique => exact fun _ _ _ _ s s' => s.unique bd s'
  exact ⟨T,fn.1,fn.2.1,read⟩

namespace ShortTable
variable (tab : ShortTable (pairs Z) setup.ω A.length δ F f u setup.z K T)
include tab

theorem unique (tab' : ShortTable (pairs Z) setup.ω A.length δ F f u setup.z K U) :
    T = U := relation_eq Z.1 tab.1.1 tab'.1.1
  (fun x g => (tab.2.2 x g).trans (tab'.2.2 x g).symm)

include bd h

theorem extends_row (out : At F i t A' K₀ V) (row : RowAt V f u U) :
    (State.mk A K T).Extends (pairs Z) ⟨A',K₀,U⟩ := by
  refine ⟨bd.joined.le out,fun ξ g xg => ?_⟩
  have xi := ((h.valid out row).family.2.1 ξ).mpr ⟨g,xg⟩
  obtain ⟨W,xw⟩ := (tab.2.1 ξ).mp ((bd.support ξ).mpr ⟨_,_,_,_,_,out,xi⟩)
  exact ⟨W,xw,((tab.2.2 _ _).mp xw).2.restriction bd h out row xg⟩

include all af hu

theorem independent (ag : Entry_d M a₀ g P)
    (hv : M.IsSetFunctionFromTo (pairs Z) v setup.θ setup.θ)
    (tab' : ShortTable (pairs Z) setup.ω A.length δ F g v setup.z K U)
    (same : CopyAt (pairs Z) π β ξ f u g v) (W : M.Domain) :
    Entry_d M ξ W T ↔ Entry_d M ξ W U := by
  constructor
  · intro xw
    obtain ⟨xk,left⟩ := (tab.2.2 _ _).mp xw
    obtain ⟨V,xv⟩ := (tab'.2.1 ξ).mp xk
    have e := left.independent bd h all af hu ag hv same ((tab'.2.2 _ _).mp xv).2
    exact e.symm ▸ xv
  · intro xw
    obtain ⟨xk,right⟩ := (tab'.2.2 _ _).mp xw
    obtain ⟨V,xv⟩ := (tab.2.1 ξ).mp xk
    have e := ((tab.2.2 _ _).mp xv).2.independent bd h all af hu ag hv same right
    exact e ▸ xv

include ok ow in
theorem valid (bt : M.mem β setup.θ) :
    (State.mk A K T).Valid (pairs Z) setup H α := by
  refine ⟨bd.valid,bd.sub,bd.small,⟨tab.1,tab.2.1,?_⟩,?_⟩
  · intro ξ W xw
    obtain ⟨xk,app⟩ := (tab.2.2 _ _).mp xw
    exact ⟨app.1,app.omits bd h ok ow all af hu xk⟩
  intro ξ W xw x y edge eq B' R' τ' stage name p pb pn cone
  obtain ⟨xk,app⟩ := (tab.2.2 _ _).mp xw
  have yd := (bd.joined.split (bd.joined.edgeLen edge)).resolve_right (by
    intro e
    subst y
    have same := ((bd.joined.edge _).mp edge).1
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) setup.θ (same ▸ bt))
  obtain ⟨_,_,_,_,_,out,xi,yp⟩ := h.together bd xk yd
  obtain ⟨_,_,layer⟩ := h.layer_at out
  obtain ⟨U,row⟩ := layer.row all af hu
  have hp := layer.legal row
  obtain ⟨g,xg⟩ := (hp.family.2.1 ξ).mp xi
  have le := tab.extends_row bd h out row
  have old := ((le.1.2 y yp).1 x).mp edge
  have xp := (ok.params.lambda.1.mem hp.graph.1).transitive y yp x
    (hp.graph.ladders.1 x y old).2.1
  have r := app.restriction bd h out row xg
  obtain ⟨c,xc,yc⟩ := eq
  exact hp.transfer le edge ⟨g,xg,c,(r.2 x c).mpr ⟨xp,xc⟩,(r.2 y c).mpr ⟨yp,yc⟩⟩
    stage name pb pn cone

end ShortTable

end Erdos739.Direct.Ladder
