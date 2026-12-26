module

public import Erdos739.LadderBoundary

@[expose] public section

/-! # Extending a union column by one value at the boundary

This lemma allows an arbitrary value, to cover both zero at a short
limit and the choices in (11). Records only test points below their top. -/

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

section
variable (I : 𝒞.Interpretation M)

set_predicate Appended / appended_m[𝒞] (ω ρ δ F f u ξ c W) in M using I :=
  ⟪functionFromTo(W,ρ,ω) ∧ entry_sat_l(δ,c,W) ∧ ∃ G, Column(F,f,u,ξ,G) ∧
    Formula.satisfies_isRestriction_iff(G,W,δ)⟫

end

theorem append_value (fn : M.IsSetFunctionFromTo (pairs Z) G δ ω)
    (len : M.SuccessorOf ρ δ) (cw : M.mem c ω) :
    ∃ W, M.IsSetFunctionFromTo (pairs Z) W ρ ω ∧ Entry_d M δ c W ∧
      M.IsRestrictionOf (pairs Z) G W δ := by
  have zf := ZFC.models_zf_l Z
  have irr := KP.mem_irrefl_d (ZF.modelsKP zf) δ
  obtainₛ W,map,read := ⟪x ∈ ρ ↦ k ∈ ω | entry_sat_l(x,k,G) ∨ (x = δ ∧ k = c)⟫ using (pairs Z)
  case total =>
    intro x xr
    rcases (len x).mp xr with xd | eq
    · obtain ⟨k,_,xk⟩ := fn.2.2 _ xd
      exact ⟨k,.inl xk⟩
    exact ⟨c,.inr ⟨Z.1.eq_of_same_members _ _ eq,rfl⟩⟩
  case unique =>
    rintro x _ a b (xa | a0) (xb | b0)
    · exact fn.1.2 _ _ _ xa xb
    · exact (irr (b0.1 ▸ fn.input_mem_of_pairMember xa)).elim
    · exact (irr (a0.1 ▸ fn.input_mem_of_pairMember xb)).elim
    · exact a0.2.trans b0.2.symm
  case bound =>
    rintro x _ k (xk | ⟨_,rfl⟩)
    · exact fn.output_mem_of_pairMember xk
    · exact cw
  refine ⟨W,map,(read δ c).mpr ⟨len.predecessor_mem,.inr ⟨rfl,rfl⟩⟩,fn.1.1,fun x k => ?_⟩
  constructor
  · intro xk
    have xd := fn.input_mem_of_pairMember xk
    exact ⟨xd,(read _ _).mpr ⟨(len x).mpr (.inl xd),.inl xk⟩⟩
  · rintro ⟨xd,xk⟩
    exact ((read _ _).mp xk).2.resolve_right fun e => irr (e.1 ▸ xd)

theorem appended_eq (len : M.SuccessorOf ρ δ)
    (left : M.IsSetFunctionFromTo (pairs Z) W ρ ω) (lc : Entry_d M δ c W)
    (lr : M.IsRestrictionOf (pairs Z) G W δ)
    (right : M.IsSetFunctionFromTo (pairs Z) V ρ ω) (rc : Entry_d M δ c V)
    (rr : M.IsRestrictionOf (pairs Z) G V δ) : W = V := by
  have lift {W V x k} (l : M.IsSetFunctionFromTo (pairs Z) W ρ ω)
      (a : Entry_d M δ c W) (b : Entry_d M δ c V)
      (p : M.IsRestrictionOf (pairs Z) G W δ) (q : M.IsRestrictionOf (pairs Z) G V δ)
      (e : Entry_d M x k W) : Entry_d M x k V := by
    rcases (len x).mp (l.input_mem_of_pairMember e) with xd | eq
    · exact ((q.2 _ _).mp ((p.2 _ _).mpr ⟨xd,e⟩)).2
    have same := Z.1.eq_of_same_members x δ eq
    subst x
    exact l.1.2 _ _ _ a e ▸ b
  exact relation_eq Z.1 left.1.1 right.1.1 (fun _ _ =>
    ⟨lift left lc rc lr rr,lift right rc lc rr lr⟩)

variable (bd : Boundary Z setup α F β γ δ Y A K)
  (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (ok : setup.Valid Z) (ow : M.mem one setup.ω)
  (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
  (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)

include bd h all af hu in
theorem Boundary.append (xk : M.mem ξ K) (cw : M.mem c setup.ω) :
    ∃ W, Appended (pairs Z) setup.ω A.length δ F f u ξ c W := by
  obtain ⟨_,_,_,_,_,out,xi⟩ := (bd.support ξ).mp xk
  obtain ⟨G,col,fn⟩ := h.column all af hu out xi bd.cut
  obtain ⟨W,map,e,rest⟩ := append_value fn bd.joined.len cw
  exact ⟨W,map,e,G,col,rest⟩

namespace Appended
variable (app : Appended (pairs Z) setup.ω A.length δ F f u ξ c W)
include app bd

theorem unique (other : Appended (pairs Z) setup.ω A.length δ F f u ξ c V) : W = V := by
  obtain ⟨G,col,lr⟩ := app.2.2
  obtain ⟨G',col',rr⟩ := other.2.2
  have eq := col.unique col'
  subst G'
  exact appended_eq bd.joined.len app.1 app.2.1 lr other.1 other.2.1 rr

include h

theorem restriction (out : At F j t A' K₀ V) (row : RowAt V f u T) (xg : Entry_d M ξ g T) :
    M.IsRestrictionOf (pairs Z) g W A'.length := by
  obtain ⟨G,col,rest⟩ := app.2.2
  have r := col.restriction h out row xg
  exact ⟨r.1,fun x k => (r.2 x k).trans
    ⟨fun e => ⟨e.1,((rest.2 x k).mp e.2).2⟩,
      fun e => ⟨e.1,(rest.2 x k).mpr ⟨h.below_cut bd.cut out _ e.1,e.2⟩⟩⟩⟩

include all af hu

theorem independent (ag : Entry_d M a₀ g P)
    (hv : M.IsSetFunctionFromTo (pairs Z) v setup.θ setup.θ)
    (same : CopyAt (pairs Z) π β ξ f u g v)
    (app' : Appended (pairs Z) setup.ω A.length δ F g v ξ c V) : W = V := by
  obtain ⟨G,col,lr⟩ := app.2.2
  obtain ⟨G',col',rr⟩ := app'.2.2
  have eq := h.independent all af ag hu hv same col col'
  subst G'
  exact appended_eq bd.joined.len app.1 app.2.1 lr app'.1 app'.2.1 rr

include ok ow in
theorem omits (xk : M.mem ξ K) :
    Q.OmitsRecords (pairs Z) setup.ω setup.E W A.length A.records := by
  intro η ea U row
  have sub := (bd.valid.test (ZFC.models_zf_l Z) (.inr row)).2.1.2.1
  rcases bd.joined.split ea with ed | rfl
  · obtain ⟨i,t,A',K₀,V,out,xi,ep⟩ := h.together bd xk ed
    obtain ⟨_,_,layer⟩ := h.layer_at out
    obtain ⟨T,atT⟩ := layer.row all af hu
    have hp := layer.legal atT
    obtain ⟨g,xg⟩ := (hp.family.2.1 ξ).mp xi
    have read := ((bd.joined.le out).2 η ep).2.2
    obtain ⟨y,ye⟩ := row.1
    have old : Q.Row (pairs Z) A'.records η U :=
      ⟨⟨y,(read y).mp ye⟩,fun x => (row.2 x).trans (read x)⟩
    have r := app.restriction bd h out atT xg
    intro n nw
    obtain ⟨l,lw,nl,odd,miss⟩ := (hp.family.2.2 ξ g xg).2 η ep U old n nw
    refine ⟨l,lw,nl,odd,fun x xu _ xl => ?_⟩
    have xp := (ok.params.lambda.1.mem hp.graph.1).transitive η ep x (sub x xu)
    exact miss x xu xp ((r.2 x l).mpr ⟨xp,xl⟩)
  · obtain ⟨G,col,r⟩ := app.2.2
    obtain ⟨_,_,_,_,_,out,xi⟩ := (bd.support ξ).mp xk
    have prev : ∀ x, M.mem x U → PreviousTop F β x :=
      fun x xu => (bd.tops x).mp ((bd.joined.recd x).mp ((row.2 x).mp xu)).2
    intro n nw
    obtain ⟨l,lw,nl,odd,miss⟩ := col.omits h ok ow all af hu out xi prev η n nw
    exact ⟨l,lw,nl,odd,fun x xu _ xl => miss x xu (sub x xu)
      ((r.2 x l).mpr ⟨sub x xu,xl⟩)⟩

end Appended

end Erdos739.Direct.Ladder
