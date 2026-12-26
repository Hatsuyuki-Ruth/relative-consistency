module

public import Erdos739.LadderJoin
public import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength

@[expose] public section

/-! # Verification of the two graph boundaries in (8) and (10) -/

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

namespace Join
variable (join : Join Z F β setup.θ γ δ Y A)
  (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
  (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
  (dl : M.mem δ setup.L) (cut : ∀ x, M.mem x δ ↔ Reached F β x)
  (tops : ∀ x, M.mem x Y ↔ PreviousTop F β x)
  (seq : M.IsCofinalOrdinalSequence (pairs Z) G β δ) (ran : M.IsRangeOf (pairs Z) Y G)
include join

theorem split (ya : M.mem y A.length) : M.mem y δ ∨ y = δ :=
  ((join.len y).mp ya).imp_right (Z.1.eq_of_same_members _ _)

include h all ok profiles cut

theorem labels_fn : M.IsSetFunction (pairs Z) A.labels := by
  refine ⟨join.labels,fun y c d yc yd => ?_⟩
  rcases join.split (join.labelLen yc) with old | rfl
  · obtain ⟨_,_,_,_,_,out,ya⟩ := History.at_cut cut old
    have read := ((join.le out).2 _ ya).2.1
    exact (h.legal all ok profiles out).1.tops.2.2.1.2 y c d ((read c).mp yc) ((read d).mp yd)
  exact ((join.label c).mp yc).2.trans ((join.label d).mp yd).2.symm

include dl tops seq ran

theorem sequence (row : ∀ x, M.mem x Y ↔ Entry_d M x δ W) :
    Q.Sequence (pairs Z) W δ β A.labels A.records :=
  ⟨Y,G,row,seq,ran,
    h.spaced all ok profiles tops (join.labels_fn h all ok profiles cut)
      (fun _ _ _ _ _ out _ tl => (((join.le out).2 _
        (h.top_mem all ok profiles out)).2.1 _).mpr tl),
    h.prefixes all ok profiles dl cut tops
      (fun _ _ _ _ _ out _ ya => ((join.le out).2 _ ya).2.2)⟩

omit h all ok profiles dl cut tops in
theorem last_edge (lim : M.IsLimitOrdinal β) (eq : β = setup.θ) :
    ∃ x, Entry_d M x δ A.graph := by
  obtain ⟨i,ib⟩ := lim.2.1
  obtain ⟨x,_,ix⟩ := seq.isSetFunctionFromTo.2.2 i ib
  exact ⟨x,(join.edge x).mpr ⟨eq,(ran x).mpr ⟨i,ix⟩⟩⟩

theorem ladders (lim : M.IsLimitOrdinal β) :
    Q.Tops (pairs Z) setup.θ A.length A.graph A.labels A.records := by
  have zf := ZFC.models_zf_l Z
  refine ⟨join.graph,?_,join.labels_fn h all ok profiles cut,?_,?_⟩
  · intro x y xy
    refine ⟨join.edgeLen xy,?_⟩
    rcases join.split (join.edgeLen xy) with old | rfl
    · obtain ⟨_,_,_,_,_,out,ya⟩ := History.at_cut cut old
      have read := (join.le out).2 _ ya
      obtain ⟨_,lt,c,cx,yc⟩ := (h.legal all ok profiles out).1.ladders.1 x y ((read.1 x).mp xy)
      exact ⟨lt,c,cx,(read.2.1 c).mpr yc⟩
    obtain ⟨eq,xY⟩ := (join.edge x).mp xy
    obtain ⟨i,_,ρ,A',P₀,D₀,K,V,e⟩ := (tops x).mp xY
    have out : At F i x ⟨ρ,A',P₀,D₀⟩ K V := e
    obtain ⟨w,l,gw,wl,xl,_⟩ := h.gap out
    have ha := (h.legal all ok profiles out).1
    have len := ok.params.lambda.1.mem ha.1
    obtain ⟨xa,lx⟩ := ha.tops.label len xl
    have ox := len.mem xa
    exact ⟨(seq.range_isCofinalSubset Z.1 ran).2.1 _ xY,γ,
      ox.transitive w (ox.transitive l lx w wl) γ gw,(join.label γ).mpr ⟨eq,rfl⟩⟩
  · intro y c yc
    rcases join.split (join.labelLen yc) with old | rfl
    · obtain ⟨_,_,_,_,_,out,ya⟩ := History.at_cut cut old
      have read := (join.le out).2 _ ya
      obtain ⟨x,xy⟩ := (h.legal all ok profiles out).1.tops.2.2.2.1 y c ((read.2.1 c).mp yc)
      exact ⟨x,(read.1 x).mpr xy⟩
    exact join.last_edge seq ran lim ((join.label c).mp yc).1
  · rintro y ⟨x,xy⟩
    rcases join.split (join.edgeLen xy) with old | rfl
    · obtain ⟨_,_,_,_,_,out,ya⟩ := History.at_cut cut old
      have hp := (h.legal all ok profiles out).1
      have read := ((join.le out).2 _ ya).1
      obtain ⟨cf,s⟩ := hp.tops.2.2.2.2 y ⟨x,(read x).mp xy⟩
      exact ⟨cf,(join.le out).keep zf (ok.params.lambda.1.mem hp.1) ya read s⟩
    have eq := ((join.edge x).mp xy).1
    have s := join.sequence h all ok profiles dl cut tops seq ran (W := A.graph)
      (fun v => ⟨fun vy => (join.edge v).mpr ⟨eq,vy⟩,fun e => ((join.edge v).mp e).2⟩)
    subst β
    exact ⟨cf_regular_length_l (pairs Z) Z ok.params.regular.1 seq,s⟩

theorem valid (lim : M.IsLimitOrdinal β) (ub : β = setup.θ ∨ M.mem β setup.θ) :
    A.Valid (pairs Z) setup.ω setup.θ setup.L := by
  have zf := ZFC.models_zf_l Z
  refine ⟨Q.succ_lt zf (Q.length_limit ok.params) dl join.len,⟨δ,join.len⟩,
    join.ladders h all ok profiles dl cut tops seq ran lim,⟨join.records,?_⟩,?_⟩
  · rintro η ⟨x,e⟩
    rcases join.split (join.recLen e) with old | rfl
    · obtain ⟨_,_,_,_,_,out,ya⟩ := History.at_cut cut old
      have hp := (h.legal all ok profiles out).1
      have read := ((join.le out).2 _ ya).2.2
      obtain ⟨_,cf,i,it,s⟩ := hp.recs.2 η ⟨x,(read x).mp e⟩
      exact ⟨join.recLen e,cf,i,it,(join.le out).keep zf (ok.params.lambda.1.mem hp.1) ya read s⟩
    have bt := ((join.recd x).mp e).1
    exact ⟨join.recLen e,Q.countable_cofinality ok.params bt seq ran,β,bt,
      join.sequence h all ok profiles dl cut tops seq ran
        (fun v => ⟨fun vy => (join.recd v).mpr ⟨bt,vy⟩,fun e' => ((join.recd v).mp e').2⟩)⟩
  · intro η ea cf empty
    rcases join.split ea with old | rfl
    · obtain ⟨_,_,_,_,_,out,ya⟩ := History.at_cut cut old
      have hp := (h.legal all ok profiles out).1
      have le := join.le out
      obtain ⟨C,club,avoid⟩ := hp.marks η ya cf fun ⟨x,e⟩ => empty ⟨x,((le.2 η ya).1 x).mpr e⟩
      refine ⟨C,club,fun a ac ⟨x,e⟩ => ?_⟩
      have ap := (ok.params.lambda.1.mem hp.1).transitive η ya a (club.1.1 a ac)
      exact avoid a ac ⟨x,((le.2 a ap).2.2 x).mp e⟩
    rcases ub with eq | bt
    · exact (empty (join.last_edge seq ran lim eq)).elim
    have eq := cf.eq (Q.countable_cofinality ok.params bt seq ran)
    exact (KP.mem_irrefl_d (ZF.modelsKP zf) setup.θ (eq ▸ ok.params.omega_lt zf)).elim

end Join

end Erdos739.Direct.Ladder
