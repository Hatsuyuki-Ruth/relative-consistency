module

public import Erdos739.LadderJoinValid

@[expose] public section

/-! # The common graph and union support at a nonzero limit -/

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

structure Boundary (Z : M.Models ZFC) (setup : Setup M)
    (α F β γ δ Y : M.Domain) (A : Q.State M) (K : M.Domain) : Prop where
  dl : M.mem δ setup.L
  cut : ∀ x, M.mem x δ ↔ Reached F β x
  tops : ∀ x, M.mem x Y ↔ PreviousTop F β x
  joined : Join Z F β setup.θ γ δ Y A
  valid : A.Valid (pairs Z) setup.ω setup.θ setup.L
  past : M.mem γ A.length
  support : Support F K
  sub : M.MemberSubset K α
  small : M.CardinalLessOrEqual (pairs Z) K setup.θ

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
include h

theorem boundary (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (lim : M.IsLimitOrdinal β) (ub : β = setup.θ ∨ M.mem β setup.θ) :
    ∃ δ Y A K, Boundary Z setup α F β γ δ Y A K := by
  have sub : M.MemberSubset β setup.θ := by
    rcases ub with eq | lt
    · subst β
      exact fun _ => id
    exact ok.params.theta.1.transitive β lt
  obtain ⟨δ,dl,cut⟩ := h.supremum all ok profiles sub
  obtain ⟨Y,G,tops,seq,ran⟩ := h.cofinal all ok profiles lim dl cut
  obtain ⟨i,ib⟩ := lim.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,s,out,step⟩ := h.read ib
  have gd := h.below_cut cut out _ (step.graph.1 _ s.past)
  obtain ⟨A,j⟩ := h.join all ok profiles dl cut (seq.range_isCofinalSubset Z.1 ran).2.1 gd
  obtain ⟨K,sup,ka,small⟩ := h.support all ok profiles sub
  exact ⟨δ,Y,A,K,dl,cut,tops,j,j.valid h all ok profiles dl cut tops seq ran lim ub,
    (j.len _).mpr (.inl gd),sup,ka,small⟩

theorem together (bd : Boundary Z setup α F β γ δ Y A K)
    (xk : M.mem ξ K) (yd : M.mem y δ) :
    ∃ i t A' K₀ V, At F i t A' K₀ V ∧ M.mem ξ K₀ ∧ M.mem y A'.length := by
  obtain ⟨i,t,A₀,K₀,V,out,xi⟩ := (bd.support ξ).mp xk
  obtain ⟨j,z,A₁,K₁,W,prev,yj⟩ := at_cut bd.cut yd
  rcases h.1.1.compare_eq_l Z.1 (h.index out) (h.index prev) with eq | ij | ji
  · subst i
    exact ⟨_,_,_,_,_,prev,(out.unique h.1.2.1 prev).2.2.1 ▸ xi,yj⟩
  · exact ⟨_,_,_,_,_,prev,(h.mono ij out prev).2.1 ξ xi,yj⟩
  · exact ⟨_,_,_,_,_,out,xi,(h.mono ji prev out).1.1 y yj⟩

end History

end Erdos739.Direct.Ladder
