module

public import Erdos739.LadderFinal

@[expose] public section

/-! # The earlier records seen by a late column

End extension carries the record at a limit i into every output at
or after i. Its row still consists of exactly the tops below i. -/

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

theorem Recorded.keep (rec' : Recorded F i A.length A.records) (le : A'.Extends (pairs Z) A) :
    Recorded F i A'.length A'.records := by
  intro lim
  obtain ⟨η,ea,cut,row⟩ := rec' lim
  exact ⟨η,le.1 η ea,cut,fun x => ((le.2 η ea).2.2 x).trans (row x)⟩

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
include h

theorem index (e : At F j t A K V) : M.mem j β := by
  obtain ⟨w,jw,_⟩ := e
  exact (h.1.2.2 j).mpr ⟨w,jw⟩

theorem mono (ij : M.mem i j) (a : At F i x A K V) (b' : At F j y A' K₀ V₀) :
    Extends Z A K V A' K₀ V₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,prev,step⟩ := h.read (h.index b')
  obtain ⟨rfl,rfl,rfl,rfl⟩ := prev.unique h.1.2.1 b'
  exact step.trans s.layer (s.le ij a)

theorem record (out : At F j t A K V) (le : i = j ∨ M.mem i j) :
    Recorded F i A.length A.records := by
  have ib := le.elim (fun eq => eq.symm ▸ h.index out)
    (h.1.1.transitive j (h.index out) i)
  obtain ⟨_,_,_,_,_,_,_,_,_,s,prev,step⟩ := h.read ib
  have rec' := s.records.keep step.graph
  rcases le with eq | ij
  · subst i
    obtain ⟨rfl,rfl,rfl,rfl⟩ := prev.unique h.1.2.1 out
    exact rec'
  exact rec'.keep (h.mono ij prev out).1

theorem valid (out : At F j t A K V) (row : RowAt V f u U) :
    (State.mk A K U).Valid (pairs Z) setup H α := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prev,step⟩ := h.read (h.index out)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := prev.unique h.1.2.1 out
  exact step.layer.legal row

theorem top (out : At F j t A K V) : ∃ l, Entry_d M t l A.labels := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prev,step⟩ := h.read (h.index out)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := prev.unique h.1.2.1 out
  obtain ⟨l,_,tl⟩ := step.top
  exact ⟨l,tl⟩

theorem row_at_limit (out : At F j t A K V) (row : RowAt V f u U)
    (le : i = j ∨ M.mem i j) (lim : M.IsLimitOrdinal i) :
    ∃ η Y, M.mem η A.length ∧ Q.Row (pairs Z) A.records η Y ∧
      ∀ x, M.mem x Y ↔ PreviousTop F i x := by
  obtain ⟨η,ea,_,rec'⟩ := h.record out le lim
  obtain ⟨l,li⟩ := lim.2.1
  have lj := le.elim (fun eq => eq ▸ li) (fun ij => (h.1.1.mem (h.index out)).transitive i ij l li)
  obtain ⟨_,_,_,_,w,_,_,_,_,_,⟨a,e⟩,_⟩ := h.read (h.1.1.transitive j (h.index out) l lj)
  have has : ∃ x, Entry_d M x η A.records :=
    ⟨w,(rec' w).mpr ⟨l,li,_,_,_,_,_,_,a,e⟩⟩
  obtain ⟨_,_,_,_,Y,_,read,_⟩ := (h.valid out row).graph.recs.2 η has
  exact ⟨η,Y,ea,⟨has,read⟩,fun x => (read x).trans (rec' x)⟩

end History

end Erdos739.Direct.Ladder
