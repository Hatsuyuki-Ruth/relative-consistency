module

public import Erdos739.LadderShortTable

@[expose] public section

/-! # Simultaneous extension at every shorter nonzero limit -/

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

theorem Boundary.restart
    (bd : Boundary Z setup α F β γ δ Y A K)
    (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
    (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z) (rb : M.mem root B)
    (ow : M.mem one setup.ω) (all : Paths Z P setup.θ X)
    (bt : M.mem β setup.θ) (lim : M.IsLimitOrdinal β) :
    ∃ V, Start Z setup H α B R π root γ X F β A K V := by
  have zf := ZFC.models_zf_l Z
  obtainₛ S',_im,V,fn,read := ⟪x ∈ X ↦ T | ∃ f u, kpair0_sat_l(x,f,u) ∧
    ShortTable(setup.ω,A.length,δ,F,f,u,setup.z,K,T)⟫ using (pairs Z)
  case total =>
    intro x hx
    obtain ⟨f,u,code,⟨a,af⟩,hu⟩ := (all x).mp hx
    obtain ⟨T,tab⟩ := bd.short_table h ok all af hu
    exact ⟨T,f,u,code,tab⟩
  case unique =>
    rintro x _ T U ⟨f,u,c,tab⟩ ⟨g,v,d,tab'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
    exact tab.unique tab'
  have get {f u T} (row : RowAt V f u T) :
      ShortTable (pairs Z) setup.ω A.length δ F f u setup.z K T ∧
        (∃ a, Entry_d M a f P) ∧ M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ := by
    obtain ⟨x,c,xt⟩ := row
    obtain ⟨hx,g,v,e,tab⟩ := (read x T).mp xt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c e
    obtain ⟨f',u',e',af,hu⟩ := (all x).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c e'
    exact ⟨tab,af,hu⟩
  have legal {f u T} (row : RowAt V f u T) :
      (State.mk A K T).Valid (pairs Z) setup H α := by
    obtain ⟨tab,⟨_,af⟩,hu⟩ := get row
    exact tab.valid bd h ok ow all af hu bt
  refine ⟨V,⟨fn.1,fn.2.1,legal,?_,?_⟩,bd.past,?_,?_⟩
  · intro f u T row
    obtain ⟨tab,⟨_,af⟩,hu⟩ := get row
    obtain ⟨i,ib⟩ := lim.2.1
    obtain ⟨_,_,_,_,out⟩ := h.at_index ib
    obtain ⟨_,_,layer⟩ := h.layer_at out
    obtain ⟨U,prev⟩ := layer.row all af hu
    obtain ⟨w,cw,wr⟩ := layer.below prev
    obtain ⟨p,cp⟩ := (State.mk A K T).code_exists zf
    exact ⟨p,cp,below_trans_l O.order rb (O.below ok cp (legal row) cw (layer.legal prev)
      (tab.extends_row bd h out prev)) wr⟩
  · intro f u T g v U ξ l r same
    obtain ⟨tab,⟨_,af⟩,hu⟩ := get l
    obtain ⟨tab',⟨_,ag⟩,hv⟩ := get r
    exact tab.independent bd h all af hu ag hv tab' same
  · intro i t A' K₀ V₀ _ out
    exact ⟨bd.joined.le out,fun ξ xi => (bd.support ξ).mpr ⟨_,_,_,_,_,out,xi⟩,
      fun _ _ _ _ prev row => ((get row).1.extends_row bd h out prev).2⟩
  · exact fun _ => ⟨δ,bd.joined.len.predecessor_mem,bd.cut,fun x =>
      (bd.joined.recd x).trans ((and_iff_right bt).trans (bd.tops x))⟩

theorem limitSteps (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (rb : M.mem root B) (ow : M.mem one setup.ω)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E) (all : Paths Z P setup.θ X) :
    LimitSteps Z setup H α B R b τ P π tags J D root γ X one := by
  intro F i it lim h
  obtain ⟨δ,Y,A,K,bd⟩ := h.boundary all ok profiles lim (.inr it)
  obtain ⟨V,s⟩ := bd.restart h O ok rb ow all it lim
  exact ⟨A,K,V,s⟩

end Erdos739.Direct.Ladder
