module

public import Erdos739.LadderRead

@[expose] public section

/-! # Starting a round after zero or a successor number of steps

At a successor cut the last output is already a common extension
of every earlier output. Only nonzero limits need a new construction. -/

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

variable {A₀ : Q.State M}

theorem Round.trans (h : Round Z setup H α B R b τ P π tags J D root X i j one A K V t A' K₀ V₀)
    (prev : Layer Z setup H α B R π root X i A K V)
    (le : Extends Z A₀ Y W A K V) :
    Extends Z A₀ Y W A' K₀ V₀ := by
  refine ⟨h.graph.trans le.1,fun ξ hy => h.support ξ (le.2.1 ξ hy),?_⟩
  intro f u T U row next
  obtain ⟨x,code,xu⟩ := next
  obtain ⟨G,xg⟩ := (prev.dom x).mp ((h.layer.dom x).mpr ⟨U,xu⟩)
  have mid : RowAt V f u G := ⟨x,code,xg⟩
  exact Preserves.trans le.1.1 (le.2.2 f u T G row mid)
    (h.extend mid ⟨x,code,xu⟩).2

theorem Start.empty (O : Stage (pairs Z) setup H α B R)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (empty : ∀ x, ¬ M.mem x i) (F X : M.Domain) :
    ∃ A K V, Start Z setup H α B R π root γ X F i A K V := by
  obtain ⟨A,K,V,next,gl,_⟩ := initial O data X i
  refine ⟨A,K,V,next,gl,fun ji => (empty _ ji).elim,fun lim => ?_⟩
  obtain ⟨x,xi⟩ := lim.2.1
  exact (empty x xi).elim

theorem History.after (h : History Z setup H α B R b τ P π tags J D root γ X one F j)
    (succ : M.SuccessorOf j i) :
    ∃ A K V, Start Z setup H α B R π root γ X F j A K V := by
  obtain ⟨k,A,K,V,t,A',K₀,V₀,sk,s,last,step⟩ := h.read succ.predecessor_mem
  have eq := Z.1.eq_of_same_members k j fun x => (sk x).trans (succ x).symm
  subst k
  refine ⟨A',K₀,V₀,step.layer,step.graph.1 _ s.past,?_,?_⟩
  · intro l w A₀ Y W lj prev
    rcases (succ l).mp lj with li | same
    · exact step.trans s.layer (s.le li prev)
    have el := Z.1.eq_of_same_members l i same
    subst l
    obtain ⟨rfl,rfl,rfl,rfl⟩ := last.unique h.1.2.1 prev
    exact ⟨Q.State.Extends.refl _ _,fun _ => id,fun _ _ _ _ p q => by
      have same := step.layer.unique p q
      subst same
      exact (step.layer.legal p).refl.2⟩
  · intro lim
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) j
      (Q.succ_lt (ZFC.models_zf_l Z) lim succ.predecessor_mem succ)).elim

end Erdos739.Direct.Ladder
