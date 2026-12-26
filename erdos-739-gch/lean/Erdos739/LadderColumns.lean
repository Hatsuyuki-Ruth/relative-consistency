module

public import Erdos739.LadderUnionOmission

@[expose] public section

/-! # The directed union of the tables of a history

The same row is available at every stage for each full pair. A
sufficiently late term therefore contains a specified column index
and vertex together. -/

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

set_predicate Cell / cell_m (F f u ξ x c) in M :=
  ⟪∃ i t ρ A P D K V U g, Prior(F,i,t,ρ,A,P,D,K,V) ∧ RowAt(V,f,u,U) ∧
    entry_sat_l(ξ,g,U) ∧ entry_sat_l(x,c,g)⟫

theorem cell_iff : Cell F f u ξ x c ↔ ∃ i t A K V U g, At F i t A K V ∧
    RowAt V f u U ∧ Entry_d M ξ g U ∧ Entry_d M x c g := by
  constructor
  · rintro ⟨i,t,ρ,G,Y,D,K,V,U,g,h⟩
    exact ⟨i,t,⟨ρ,G,Y,D⟩,K,V,U,g,h⟩
  · rintro ⟨i,t,A,K,V,U,g,h⟩
    exact ⟨i,t,_,_,_,_,K,V,U,g,h⟩

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
include h

theorem layer_at (out : At F j t A K V) :
    ∃ l, M.SuccessorOf l j ∧ Layer Z setup H α B R π root X l A K V := by
  obtain ⟨l,_,_,_,_,_,_,_,succ,_,atJ,last⟩ := h.read (h.index out)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := atJ.unique h.1.2.1 out
  exact ⟨l,succ,last.layer⟩

theorem extends_rows (a : At F i t A K V) (b' : At F j y A' K₀ V₀)
    (r : RowAt V f u U) (s : RowAt V₀ f u T) (le : i = j ∨ M.mem i j) :
    (State.mk A' K₀ T).Extends (pairs Z) ⟨A,K,U⟩ := by
  rcases le with eq | ij
  · subst j
    obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique h.1.2.1 b'
    obtain ⟨_,_,layer⟩ := h.layer_at a
    have same := layer.unique r s
    subst T
    exact (layer.legal r).refl
  have ext := h.mono ij a b'
  exact ⟨ext.1,ext.2.2 _ _ _ _ r s⟩

theorem cell_unique (left : Cell F f u ξ x c) (right : Cell F f u ξ x k) : c = k := by
  obtain ⟨i,t,A,K,V,U,g,atI,row,xg,xc⟩ := cell_iff.mp left
  obtain ⟨j,y,A',K₀,V₀,T,w,atJ,row',xw,xk⟩ := cell_iff.mp right
  have cmp := h.1.1.compare_eq_l Z.1 (h.index atI) (h.index atJ)
  by_cases le : i = j ∨ M.mem i j
  · obtain ⟨v,xv,rest⟩ := (h.extends_rows atI atJ row row' le).2 ξ g xg
    have fam := (h.valid atJ row').family
    have eq := fam.1.2 ξ v w xv xw
    subst v
    exact (fam.2.2 ξ w xw).1.1.2 x c k ((rest.2 x c).mp xc).2 xk
  · have ji := (cmp.resolve_left (fun eq => le (.inl eq))).resolve_left (fun ij => le (.inr ij))
    obtain ⟨v,xv,rest⟩ := (h.extends_rows atJ atI row' row (.inr ji)).2 ξ w xw
    have fam := (h.valid atI row).family
    have eq := fam.1.2 ξ v g xv xg
    subst v
    exact (fam.2.2 ξ g xg).1.1.2 x c k xc ((rest.2 x k).mp xk).2

theorem cell_total (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (out : At F j t A K V) (xk : M.mem ξ K) (hx : Reached F β x) :
    ∃ c, Cell F f u ξ x c := by
  have both {i y A' K₀ V₀} (atI : At F i y A' K₀ V₀)
      (present : M.mem ξ K₀) (xa : M.mem x A'.length) : ∃ c, Cell F f u ξ x c := by
    obtain ⟨_,_,layer⟩ := h.layer_at atI
    obtain ⟨U,row⟩ := layer.row all af hu
    have fam := (layer.legal row).family
    obtain ⟨g,xg⟩ := (fam.2.1 ξ).mp present
    obtain ⟨c,_,xc⟩ := (fam.2.2 ξ g xg).1.2.2 x xa
    exact ⟨c,cell_iff.mpr ⟨_,_,_,_,_,_,_,atI,row,xg,xc⟩⟩
  obtain ⟨i,ib,y,ρ,G,Y,D₀,K₀,V₀,prev,xa⟩ := hx
  have atI : At F i y ⟨ρ,G,Y,D₀⟩ K₀ V₀ := prev
  rcases h.1.1.compare_eq_l Z.1 ib (h.index out) with eq | ij | ji
  · subst i
    have same := (atI.unique h.1.2.1 out).2.2.1
    exact both atI (same.symm ▸ xk) xa
  · exact both out xk ((h.mono ij atI out).1.1 x xa)
  · exact both atI ((h.mono ji out atI).2.1 ξ xk) xa

end History

end Erdos739.Direct.Ladder
