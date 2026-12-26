module

public import Erdos739.LadderHistory

@[expose] public section

/-! # Reading a round in an internal history

Only rows earlier than i matter to the starting layer. Restricting
the sequence to i leaves the supremum and the recorded tops unchanged. -/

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

variable {w' F' : M.Domain}

theorem At.unique (fn : M.IsSetFunction (pairs Z) F) (a : At F i t A K V)
    (b : At F i w A' K₀ V₀) : t = w ∧ A = A' ∧ K = K₀ ∧ V = V₀ := by
  obtain ⟨x,ix,y,code,st⟩ := a
  obtain ⟨x',ix',y',code',st'⟩ := b
  have eq := fn.2 i x x' ix ix'
  subst x'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
  have same : State.mk A K V = State.mk A' K₀ V₀ := State.Code.unique st st'
  cases same
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem prior_iff (rest : M.IsRestrictionOf (pairs Z) F' F i) (ji : M.mem j i) :
    Prior F' j t ρ G P D K V ↔ Prior F j t ρ G P D K V :=
  exists_congr fun w => and_congr ((rest.2 j w).trans (and_iff_right ji)) Iff.rfl

theorem Recorded.unrestrict (rec' : Recorded F' i ρ D)
    (rest : M.IsRestrictionOf (pairs Z) F' F i) : Recorded F i ρ D := by
  intro lim
  obtain ⟨η,er,cut,tops⟩ := rec' lim
  refine ⟨η,er,fun x => (cut x).trans ?_,fun x => (tops x).trans ?_⟩
  · constructor <;> rintro ⟨j,ji,t,β,G,P,Y,K,V,e,xb⟩
    · exact ⟨j,ji,t,β,G,P,Y,K,V,(prior_iff rest ji).mp e,xb⟩
    · exact ⟨j,ji,t,β,G,P,Y,K,V,(prior_iff rest ji).mpr e,xb⟩
  · constructor <;> rintro ⟨j,ji,β,G,P,Y,K,V,e⟩
    · exact ⟨j,ji,β,G,P,Y,K,V,(prior_iff rest ji).mp e⟩
    · exact ⟨j,ji,β,G,P,Y,K,V,(prior_iff rest ji).mpr e⟩

theorem Start.unrestrict (s : Start Z setup H α B R π root γ X F' i A K V)
    (rest : M.IsRestrictionOf (pairs Z) F' F i) :
    Start Z setup H α B R π root γ X F i A K V :=
  ⟨s.layer,s.past,fun {_ t _ _ _} ji e =>
    s.le (t := t) ji ((prior_iff rest ji).mpr e),s.records.unrestrict rest⟩

theorem History.read (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
    (ib : M.mem i β) :
    ∃ j A K V t A' K₀ V₀, M.SuccessorOf j i ∧
      Start Z setup H α B R π root γ X F i A K V ∧ At F i t A' K₀ V₀ ∧
      Round Z setup H α B R b τ P π tags J D root X i j one A K V t A' K₀ V₀ := by
  obtain ⟨w,iw⟩ := (h.1.2.2 i).mp ib
  obtain ⟨F',rest,k,j,ρ,G,Y,D₀,K,V,t,σ,G',Y',D',K₀,V₀,dom,succ,s,out,step⟩ :=
    h.2 i ib w iw
  have eq := dom.eq Z.1 (rest.isDomainOf h.1.2.2 (h.1.1.transitive i ib))
  subst k
  let L : Q.State M := ⟨ρ,G,Y,D₀⟩
  let L' : Q.State M := ⟨σ,G',Y',D'⟩
  have prev : Start Z setup H α B R π root γ X F' i L K V := start_iff.mp s
  exact ⟨j,L,K,V,t,L',K₀,V₀,succ,prev.unrestrict rest,⟨w,iw,out⟩,round_iff.mp step⟩

end Erdos739.Direct.Ladder
