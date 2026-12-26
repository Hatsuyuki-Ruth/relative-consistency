module

public import Erdos739.LadderCut

@[expose] public section

/-! # Strict spacing around the chosen tops

The length just before a step bounds every preceding graph. It is a
single witness to (3), including at limit positions in the sequence. -/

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

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
  (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
include h

theorem gap (out : At F j t A K V) :
    ∃ ρ l, M.mem γ ρ ∧ M.mem ρ l ∧ Entry_d M t l A.labels ∧
      ∀ i x A' K₀ V₀, M.mem i j → At F i x A' K₀ V₀ → M.MemberSubset A'.length ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,atJ,step⟩ := h.read (h.index out)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := atJ.unique h.1.2.1 out
  obtain ⟨l,rl,tl⟩ := step.top
  exact ⟨_,l,s.past,rl,tl,fun _ _ _ _ _ ij p => (s.le ij p).1.1⟩

include ok all profiles

theorem top_mem (out : At F j t A K V) : M.mem t A.length := by
  obtain ⟨_,lab⟩ := h.top out
  have ha := (h.legal all ok profiles out).1
  exact (ha.tops.label (ok.params.lambda.1.mem ha.1) lab).1

theorem before (prev : At F i x A' K₀ V₀) (out : At F j t A K V) (ij : M.mem i j) :
    M.MemberSubset A'.length t := by
  obtain ⟨ρ,l,_,rl,tl,old⟩ := h.gap out
  have ha := (h.legal all ok profiles out).1
  have len := ok.params.lambda.1.mem ha.1
  obtain ⟨ta,lt⟩ := ha.tops.label len tl
  have ot := len.mem ta
  exact fun y ya => ot.transitive ρ (ot.transitive l lt ρ rl) y
    (old i x A' K₀ V₀ ij prev y ya)

theorem increasing (prev : At F i x A' K₀ V₀) (out : At F j t A K V) :
    M.mem x t ↔ M.mem i j := by
  refine ⟨fun xt => ?_,fun ij => h.before all ok profiles prev out ij x
    (h.top_mem all ok profiles prev)⟩
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z))
  rcases h.1.1.compare_eq_l Z.1 (h.index prev) (h.index out) with eq | ij | ji
  · subst i
    exact (irr t ((prev.unique h.1.2.1 out).1 ▸ xt)).elim
  · exact ij
  have tx := h.before all ok profiles out prev ji t (h.top_mem all ok profiles out)
  have ox := (ok.params.lambda.1.mem (h.legal all ok profiles prev).1.1).mem
    (h.top_mem all ok profiles prev)
  exact (irr x (ox.transitive t tx x xt)).elim

theorem spaced (tops : ∀ x, M.mem x Y ↔ PreviousTop F β x)
    (lab : M.IsSetFunction (pairs Z) G)
    (keep : ∀ j t A K V, At F j t A K V → ∀ l, Entry_d M t l A.labels → Entry_d M t l G) :
    Spaced (pairs Z) G Y := by
  intro t ty c tc _
  obtain ⟨j,_,ρ,A,P₀,D₀,K,V,e⟩ := (tops t).mp ty
  have out : At F j t ⟨ρ,A,P₀,D₀⟩ K V := e
  obtain ⟨b',l,_,bl,tl,old⟩ := h.gap out
  have same := lab.2 t l c (keep _ _ _ _ _ out l tl) tc
  refine ⟨b',same ▸ bl,?_⟩
  intro x xy xt
  obtain ⟨i,_,σ,G',Y',D',K₀,V₀,e'⟩ := (tops x).mp xy
  have prev : At F i x ⟨σ,G',Y',D'⟩ K₀ V₀ := e'
  have ij := (h.increasing all ok profiles prev out).mp xt
  exact .inr (old _ _ _ _ _ ij prev x (h.top_mem all ok profiles prev))

end History

end Erdos739.Direct.Ladder
