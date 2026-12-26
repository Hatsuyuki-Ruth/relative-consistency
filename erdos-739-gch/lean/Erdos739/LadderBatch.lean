module

public import Erdos739.LadderLayer

@[expose] public section

/-! # Ground-model replacement for a simultaneous update

The empty flag indicates an idle step. In that case every history
uses the prescribed extension function at every index. -/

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

set_predicate CutFor / cutFor_m[𝒞] (z flag α π i f u g v C) in M using I :=
  ⟪∀ ξ, ξ ∈ C ↔ ¬ Formula.satisfies_extensionalEq_iff_eq(flag,z) ∧
    ξ ∈ α ∧ CopyAt(π,i,ξ,f,u,g,v)⟫

set_predicate Transform / transform_m[𝒞] (z flag α π i g v V T₀ W J x U) in M using I :=
  ⟪∃ f u T C, kpair0_sat_l(x,f,u) ∧ entry_sat_l(x,T,V) ∧
    CutFor(z,flag,α,π,i,f,u,g,v,C) ∧ Updated(z,C,T,T₀,W,J,U)⟫

end

theorem CutFor.active (cut : CutFor (pairs Z) z flag α π i f u g v C₀) (on : flag ≠ z) :
    Region (pairs Z) α π i f u g v C₀ :=
  fun ξ => (cut ξ).trans (and_iff_right on)

theorem CutFor.idle (cut : CutFor (pairs Z) setup.z flag α π i f u g v C₀)
    (ok : setup.Valid Z) (off : flag = setup.z) : C₀ = setup.z :=
  Z.1.eq_of_same_members _ _ (fun ξ =>
    iff_of_false (fun e => ((cut ξ).mp e).1 off) (ok.zero ξ))

theorem CutFor.same (cut : CutFor (pairs Z) z flag α π i f u g v C₀)
    (cut' : CutFor (pairs Z) z flag α π i f₀ u₀ g v C₁)
    (agree : CopyAt (pairs Z) π i ξ f u f₀ u₀) :
    M.mem ξ C₀ ↔ M.mem ξ C₁ := by
  by_cases on : flag ≠ z
  · exact (cut.active on).same (cut'.active on) agree
  exact iff_of_false (fun e => on (((cut ξ).mp e).1)) (fun e => on (((cut' ξ).mp e).1))

structure Batch (Z : M.Models ZFC)
    (z flag α π i g v X V T₀ W J V₀ : M.Domain) : Prop where
  fn : M.IsSetFunction (pairs Z) V₀
  dom : M.IsDomainOf (pairs Z) X V₀
  read : ∀ {x U}, Entry_d M x U V₀ → Transform (pairs Z) z flag α π i g v V T₀ W J x U

theorem Layer.batch (h : Layer Z setup H α B R π root X i A K V)
    (all : Paths Z P setup.θ X) (hq : q.Valid (pairs Z) setup H α)
    (pick : Policy Z setup A q.graph t one W) (flag g v : M.Domain) :
    ∃ V₀, Batch Z setup.z flag α π i g v X V q.table W q.support V₀ := by
  have zf := ZFC.models_zf_l Z
  obtainₛ Y,_im,V₀,fn,read := ⟪x ∈ X ↦ U |
    Transform(setup.z,flag,α,π,i,g,v,V,q.table,W,q.support,x,U)⟫ using (pairs Z)
  case total =>
    intro x hx
    obtain ⟨f,u,code,_⟩ := (all x).mp hx
    obtain ⟨T,xt⟩ := (h.dom x).mp hx
    obtainₛ C,spec := ⟪ξ ∈ α | flag ≠ setup.z ∧ CopyAt(π,i,ξ,f,u,g,v)⟫ using (pairs Z)
    have cut : CutFor (pairs Z) setup.z flag α π i f u g v C :=
      fun ξ => (spec ξ).trans and_left_comm
    obtain ⟨U,upd⟩ := update pick (h.legal (f := f) (u := u) ⟨x,code,xt⟩) hq C
    exact ⟨U,f,u,T,C,code,xt,cut,upd⟩
  case unique =>
    rintro x _ U U' ⟨f,u,T,C,c,xt,cut,upd⟩ ⟨f',u',T',C',c',xt',cut',upd'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
    have et := h.fn.2 x T T' xt xt'
    have ec := Z.1.eq_of_same_members C C' (fun ξ => (cut ξ).trans (cut' ξ).symm)
    subst T' C'
    exact upd.eq Z.1 upd'
  exact ⟨V₀,fn.1,fn.2.1,fun {x U} e => ((read x U).mp e).2⟩

theorem Batch.atRow (batch : Batch Z z flag α π i g v X V T₀ W J V₀)
    (row : RowAt V₀ f u U) :
    ∃ T C, RowAt V f u T ∧ CutFor (pairs Z) z flag α π i f u g v C ∧
      Updated (pairs Z) z C T T₀ W J U := by
  obtain ⟨x,code,xu⟩ := row
  obtain ⟨f',u',T,C,c,xt,cut,upd⟩ := batch.read xu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code c
  exact ⟨T,C,⟨x,code,xt⟩,cut,upd⟩

end Erdos739.Direct.Ladder
