module

public import Erdos739.LadderOmission

@[expose] public section

/-! # Omission on the whole common sequence

It suffices to find any step at which the column is already present.
Its actual table controls the prefix through that step, and all later
values on the sequence are even or 1. The argument applies to both
the shorter records and the final ladder. -/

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
include h

theorem earlier_top (ok : setup.Valid Z) (out : At F j t A K V)
    (row : RowAt V f u U) (prev : At F i x A' K₀ V₀) (le : i = j ∨ M.mem i j) :
    M.mem x A.length := by
  have ha := (h.valid out row).graph
  obtain ⟨l,xl⟩ := h.top prev
  have lab : Entry_d M x l A.labels := by
    rcases le with eq | ij
    · subst i
      obtain ⟨rfl,rfl,rfl,rfl⟩ := prev.unique h.1.2.1 out
      exact xl
    obtain ⟨z,code,zu⟩ := row
    obtain ⟨_,_,_,_,_,_,_,_,_,_,atI,step⟩ := h.read (h.index prev)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := atI.unique h.1.2.1 prev
    obtain ⟨_,_,_,_,_,_,_,_,_,_,atJ,last⟩ := h.read (h.index out)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := atJ.unique h.1.2.1 out
    obtain ⟨T,zt⟩ := (step.layer.dom z).mp ((last.layer.dom z).mpr ⟨U,zu⟩)
    have hv := (step.layer.legal (f := f) (u := u) ⟨z,code,zt⟩).graph
    have len := (hv.tops.label (ok.params.lambda.1.mem hv.1) xl).1
    exact (((h.mono ij prev out).1.2 _ len).2.1 l).mpr xl
  exact (ha.tops.label (ok.params.lambda.1.mem ha.1) lab).1

/-- No assumption is made on the colours at earlier tops when the
column first enters the support. -/
theorem omits (ok : setup.Valid Z) (ow : M.mem one setup.ω)
    (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (out : At F j t A K V) (xk : M.mem ξ K)
    (fn : M.IsSetFunction (pairs Z) G)
    (keep : ∀ i x A' K₀ V₀, At F i x A' K₀ V₀ → ∀ T g,
      RowAt V₀ f u T → Entry_d M ξ g T → ∀ y c, Entry_d M y c g → Entry_d M y c G)
    (tops : ∀ x, M.mem x Y → PreviousTop F β x) (ρ : M.Domain) :
    Q.Omits (pairs Z) setup.ω setup.E G ρ Y := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  have lim := ok.params.omega.isLimitOrdinal kp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,atJ,last⟩ := h.read (h.index out)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := atJ.unique h.1.2.1 out
  obtain ⟨U,row⟩ := last.layer.row all af hu
  have fam := (last.layer.legal row).family
  obtain ⟨g,xg⟩ := (fam.2.1 ξ).mp xk
  have col := (fam.2.2 ξ g xg).1
  obtain ⟨δ,succ⟩ := KP.exists_successor kp j
  have first := (h.misses ok out row xg).add ok col succ h.1.2.1 out
  intro n nw
  obtain ⟨m,mw,nm,om⟩ := Q.larger zf lim nw ow
  obtain ⟨c,cw,mc,odd,miss⟩ := first m mw
  have oc := lim.1.mem cw
  refine ⟨c,cw,oc.transitive m mc n nm,odd,?_⟩
  intro x xy _ xc
  obtain ⟨i,ib,ρ₀,G₀,P₀,D₀,K₀,V₀,atI⟩ := tops x xy
  let A₀ : Q.State M := ⟨ρ₀,G₀,P₀,D₀⟩
  have prev : At F i x A₀ K₀ V₀ := atI
  have early (le : i = j ∨ M.mem i j) : False := by
    have id' := (succ i).mpr (le.elim (fun eq => .inr (eq ▸ fun _ => Iff.rfl)) Or.inl)
    have xa := h.earlier_top ok out row prev le
    obtain ⟨k,_,xv⟩ := col.2.2 x xa
    have eq := fn.2 x k c (keep _ _ _ _ _ out _ _ row xg _ _ xv) xc
    exact miss x ⟨i,id',ρ₀,G₀,P₀,D₀,K₀,V₀,atI⟩ (eq ▸ xv)
  rcases h.1.1.compare_eq_l Z.1 ib (h.index out) with eq | ij | ji
  · exact early (.inl eq)
  · exact early (.inr ij)
  obtain ⟨_,_,_,_,_,_,_,_,_,s,atI',step⟩ := h.read ib
  obtain ⟨rfl,rfl,rfl,rfl⟩ := prev.unique h.1.2.1 atI'
  obtain ⟨T,row'⟩ := step.layer.row all af hu
  have hp := step.layer.legal row'
  have present := (s.le ji out).2.1 ξ xk
  obtain ⟨v,xv⟩ := (hp.family.2.1 ξ).mp (step.support ξ present)
  have xa := (step.top.spacing ok hp.graph).1
  obtain ⟨k,_,xv'⟩ := (hp.family.2.2 ξ v xv).1.2.2 x xa
  have eq := fn.2 x k c (keep _ _ _ _ _ prev _ _ row' xv _ _ xv') xc
  subst k
  rcases step.limited row' present xv xv' with eq | even
  · exact KP.mem_irrefl_d kp c (oc.transitive m mc c (eq ▸ om))
  exact odd even

end History

end Erdos739.Direct.Ladder
