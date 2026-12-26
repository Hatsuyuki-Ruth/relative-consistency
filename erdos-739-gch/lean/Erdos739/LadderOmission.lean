module

public import Erdos739.LadderRecords

@[expose] public section

/-! # Omission on the prefix at first appearance

Induct inside the model on the number of earlier tops. A successor
adds just one possible value. At a nonzero limit the record in (8)
already requires the column to miss unboundedly many odd colours.
This avoids counting a possibly nonstandard finite tail externally. -/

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

set_predicate Misses / misses_m (ω E F i g) in M :=
  ⟪∀ n ∈ ω, ∃ c ∈ ω, n ∈ c ∧ ¬ c ∈ E ∧
    ∀ x, PreviousTop(F,i,x) → ¬ entry_sat_l(x,c,g)⟫

theorem Misses.add (h : Misses setup.ω setup.E F i g) (ok : setup.Valid Z)
    (fn : M.IsSetFunctionFromTo (pairs Z) g ρ setup.ω) (succ : M.SuccessorOf j i)
    (seq : M.IsSetFunction (pairs Z) F) (out : At F i t A K V) :
    Misses setup.ω setup.E F j g := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  have lim := ok.params.omega.isLimitOrdinal kp
  intro n nw
  have bound : ∃ m, M.mem m setup.ω ∧ M.mem n m ∧ ∀ c, Entry_d M t c g → M.mem c m := by
    by_cases any : ∃ c, Entry_d M t c g
    · obtain ⟨d,td⟩ := any
      obtain ⟨m,mw,nm,dm⟩ := Q.larger zf lim nw (fn.output_mem_of_pairMember td)
      exact ⟨m,mw,nm,fun c tc => fn.1.2 t d c td tc ▸ dm⟩
    obtain ⟨m,mw,nm⟩ := lim.2.2 n nw
    exact ⟨m,mw,nm,fun c tc => (any ⟨c,tc⟩).elim⟩
  obtain ⟨m,mw,nm,bd⟩ := bound
  obtain ⟨c,cw,mc,odd,miss⟩ := h m mw
  have oc := lim.1.mem cw
  refine ⟨c,cw,oc.transitive m mc n nm,odd,?_⟩
  rintro x ⟨l,lj,β,G,Y,D₀,J,W,e⟩ xc
  rcases (succ l).mp lj with li | eq
  · exact miss x ⟨l,li,β,G,Y,D₀,J,W,e⟩ xc
  have same := Z.1.eq_of_same_members l i eq
  subst l
  have xt := (At.unique seq (A := ⟨β,G,Y,D₀⟩) e out).1
  subst x
  exact KP.mem_irrefl_d kp c (oc.transitive m mc c (bd c xc))

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
include h

theorem misses (ok : setup.Valid Z) (out : At F j t A K V)
    (row : RowAt V f u U) (col : Entry_d M ξ g U) :
    Misses setup.ω setup.E F j g := by
  have zf := ZFC.models_zf_l Z
  have oj := h.1.1.mem (h.index out)
  obtain ⟨fn,omit'⟩ := (h.valid out row).family.2.2 ξ g col
  let goal (i : M.Domain) := (i = j ∨ M.mem i j) → Misses setup.ω setup.E F i g
  suffices proof : goal j from proof (.inl rfl)
  apply oj.induction goal
  · obtainₛ Y,spec := ⟪i ∈ j | ¬ ((i = j ∨ i ∈ j) → Misses(setup.ω,setup.E,F,i,g))⟫
    exact ⟨Y,spec⟩
  intro i oi ih le
  rcases oi.classify Z.1 with empty | ⟨k,_,succ⟩ | lim
  · intro n nw
    obtain ⟨c,cw,nc,odd⟩ := Q.odd_above zf ok.params nw
    exact ⟨c,cw,nc,odd,fun _ ⟨l,li,_⟩ => (empty l li).elim⟩
  · have ki := succ.predecessor_mem
    have kj := le.elim (fun eq => eq ▸ ki) (fun ij => oj.transitive i ij k ki)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,atK,_⟩ := h.read (h.1.1.transitive j (h.index out) k kj)
    exact (ih k ki (.inr kj)).add ok fn succ h.1.2.1 atK
  · obtain ⟨η,Y,ea,test,read⟩ := h.row_at_limit out row le lim
    intro n nw
    obtain ⟨c,cw,nc,odd,miss⟩ := omit' η ea Y test n nw
    exact ⟨c,cw,nc,odd,fun x prev xc =>
      miss x ((read x).mpr prev) (fn.input_mem_of_pairMember xc) xc⟩

end History

end Erdos739.Direct.Ladder
