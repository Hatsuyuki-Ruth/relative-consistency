module

public import Erdos739.LadderSpacing

@[expose] public section

/-! # Enumerating the ladder at a limit

The supremum of the graph lengths is the union of the chosen tops.
This gives one cofinal enumeration in the model and covers both
the countable records and the final ladder of length θ. -/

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
include h

theorem enumerate :
    ∃ Y G, (∀ x, M.mem x Y ↔ PreviousTop F β x) ∧ M.IsRangeOf (pairs Z) Y G ∧
      M.IsSequenceOfLength (pairs Z) G β ∧
      ∀ i t, Entry_d M i t G ↔ ∃ A K V, At F i t A K V := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y,im,G,fn,read := ⟪i ∈ β ↦ t | ∃ ρ A G D K V,
    Prior(F,i,t,ρ,A,G,D,K,V)⟫ using (pairs Z)
  case total =>
    intro i ib
    obtain ⟨t,A,K,V,out⟩ := h.at_index ib
    exact ⟨t,_,_,_,_,K,V,out⟩
  case unique =>
    rintro i _ t x ⟨ρ,A,G,D₀,K,V,e⟩ ⟨σ,A',G',D',K',V',e'⟩
    exact (At.unique h.1.2.1 (A := ⟨ρ,A,G,D₀⟩) (A' := ⟨σ,A',G',D'⟩) e e').1
  refine ⟨Y,G,im,?_,⟨h.1.1,fn.1,fn.2.1⟩,?_⟩
  · intro x
    refine (im x).trans ⟨?_,?_⟩
    · rintro ⟨i,ib,e⟩
      exact ⟨i,(read i x).mpr ⟨ib,e⟩⟩
    · rintro ⟨i,ix⟩
      exact ⟨i,(read i x).mp ix⟩
  · intro i t
    refine (read i t).trans ⟨?_,?_⟩
    · rintro ⟨_,ρ,A,G,D₀,K,V,e⟩
      exact ⟨⟨ρ,A,G,D₀⟩,K,V,e⟩
    · rintro ⟨A,K,V,out⟩
      exact ⟨h.index out,_,_,_,_,K,V,out⟩

include all ok profiles

theorem cofinal (lim : M.IsLimitOrdinal β) (dl : M.mem δ setup.L)
    (cut : ∀ x, M.mem x δ ↔ Reached F β x) :
    ∃ Y G, (∀ x, M.mem x Y ↔ PreviousTop F β x) ∧
      M.IsCofinalOrdinalSequence (pairs Z) G β δ ∧ M.IsRangeOf (pairs Z) Y G := by
  obtain ⟨Y,G,tops,ran,seq,read⟩ := h.enumerate
  have od := ok.params.lambda.1.mem dl
  have td {i t} (it : Entry_d M i t G) : M.mem t δ := by
    obtain ⟨A,K,V,out⟩ := (read i t).mp it
    exact (cut t).mpr ⟨i,h.index out,t,_,_,_,_,K,V,out,h.top_mem all ok profiles out⟩
  have yd : M.MemberSubset Y δ := by
    intro t ty
    obtain ⟨_,it⟩ := (ran t).mp ty
    exact td it
  have un : M.IsUnionOf δ Y := by
    intro x
    constructor
    · intro xd
      obtain ⟨i,ib,t,ρ,A,G',D₀,K,V,e,xr⟩ := (cut x).mp xd
      have prev : At F i t ⟨ρ,A,G',D₀⟩ K V := e
      obtain ⟨j,jb,ij⟩ := lim.2.2 i ib
      obtain ⟨y,A',K₀,V₀,out⟩ := h.at_index jb
      exact ⟨y,(tops y).mpr ⟨j,jb,_,_,_,_,K₀,V₀,out⟩,
        h.before all ok profiles prev out ij x xr⟩
    · rintro ⟨y,hy,xy⟩
      exact od.transitive y (yd y hy) x xy
  have ld : M.IsLimitOrdinal δ := by
    obtain ⟨i,ib⟩ := lim.2.1
    obtain ⟨t,it⟩ := (seq.2.2 i).mp ib
    refine ⟨od,⟨t,td it⟩,fun x xd => ?_⟩
    obtain ⟨y,hy,xy⟩ := (un x).mp xd
    exact ⟨y,yd y hy,xy⟩
  have ord : M.IsOrdinalValuedSequence (pairs Z) G β :=
    ⟨seq,fun _ _ _ it => od.mem (td it)⟩
  refine ⟨Y,G,tops,⟨ld,⟨ord,?_⟩,⟨od,ord,Y,ran,un⟩,fun _ _ _ it => td it⟩,ran⟩
  intro i _ j _ ij x t ix jt
  obtain ⟨_,_,_,prev⟩ := (read i x).mp ix
  obtain ⟨_,_,_,out⟩ := (read j t).mp jt
  exact (h.increasing all ok profiles prev out).mpr ij

end History

end Erdos739.Direct.Ladder
