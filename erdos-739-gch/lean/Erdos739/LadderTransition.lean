module

public import Erdos739.LadderBatch

@[expose] public section

/-! # From one simultaneous layer to the next

A reference row supplies the new common graph and support. At an idle
step its table is ignored. At a selected step the copy decisions compare
all histories with that row. -/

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

variable {C : M.Domain}

/-- A legal transition for all histories with the same extension
function. The selected extension q is also used as a reference at
idle steps, where the copy region is always empty. -/
structure Transition (Z : M.Models ZFC) (setup : Setup M)
    (H α B R π root X i : M.Domain) (A : Q.State M) (K V : M.Domain)
    (q : State M) (t one flag g v W V₀ : M.Domain) : Prop where
  ok : setup.Valid Z
  ord : M.IsOrdinal α
  before : Layer Z setup H α B R π root X i A K V
  sel : q.Valid (pairs Z) setup H α
  ref : ∃ T, RowAt V g v T ∧ q.Extends (pairs Z) ⟨A,K,T⟩
  top : Above A.length t q.graph
  pick : Policy Z setup A q.graph t one W
  batch : Batch Z setup.z flag α π i g v X V q.table W q.support V₀

theorem advance (h : Layer Z setup H α B R π root X i A K V)
    (all : Paths Z P setup.θ X) (ok : setup.Valid Z) (oa : M.IsOrdinal α)
    (ref : RowAt V g v T) (hq : q.Valid (pairs Z) setup H α)
    (ext : q.Extends (pairs Z) ⟨A,K,T⟩) (top : Above A.length t q.graph)
    (ow : M.mem one setup.ω) (flag : M.Domain) :
    ∃ W V₀, Transition Z setup H α B R π root X i A K V q t one flag g v W V₀ := by
  obtain ⟨W,pick⟩ := policy ok (h.legal ref).graph hq.graph ext.1 top ow
  obtain ⟨V₀,batch⟩ := h.batch all hq pick flag g v
  exact ⟨W,V₀,ok,oa,h,hq,⟨T,ref,ext⟩,top,pick,batch⟩

namespace Transition
variable (h : Transition Z setup H α B R π root X i A K V q t one flag g v W V₀)
include h

theorem spliced (row : RowAt V₀ f u U) :
    ∃ T C, RowAt V f u T ∧ CutFor (pairs Z) setup.z flag α π i f u g v C ∧
      Splice Z setup H α ⟨A,K,T⟩ q t one W C U := by
  obtain ⟨T,C,old,cut,upd⟩ := h.batch.atRow row
  obtain ⟨S,sel,ext⟩ := h.ref
  refine ⟨T,C,old,cut,?_⟩
  by_cases off : flag = setup.z
  · have eq := cut.idle h.ok off
    subst C
    exact idle_step h.ok (h.before.legal old) h.sel ext.1
      (ext.support (h.before.legal sel) h.sel) h.pick upd
  · exact copy_step h.ok h.ord (h.before.legal old) (h.before.legal sel) h.sel ext rfl rfl
      (fun _ agree => h.before.dep old sel agree) h.pick (cut.active off) upd

theorem extends_row (row : RowAt V₀ f u U) (prev : RowAt V f u T) :
    (State.mk q.graph q.support U).Extends (pairs Z) ⟨A,K,T⟩ := by
  obtain ⟨S,_,old,_,step⟩ := h.spliced row
  have eq := h.before.unique old prev
  subst S
  exact step.extends_old

theorem follows (on : flag ≠ setup.z) (row : RowAt V₀ f u U)
    (pf : AgreeBelow (pairs Z) f g i) (ans : AgreeBelow (pairs Z) u v i) :
    U = q.table := by
  obtain ⟨_,_,_,cut,step⟩ := h.spliced row
  exact step.full_copy (cut.active on) pf ans

theorem layer (O : Stage (pairs Z) setup H α B R) (rb : M.mem root B)
    (sub : M.MemberSubset i j) :
    Layer Z setup H α B R π root X j q.graph q.support V₀ := by
  refine ⟨h.batch.fn,h.batch.dom,?_,?_,?_⟩
  · intro f u U row
    obtain ⟨_,_,_,_,step⟩ := h.spliced row
    exact step.valid
  · intro f u U row
    obtain ⟨_,_,prev,_,step⟩ := h.spliced row
    obtain ⟨p,code,pr⟩ := h.before.below prev
    obtain ⟨w,cw⟩ := (State.mk q.graph q.support U).code_exists (ZFC.models_zf_l Z)
    have wp := O.below h.ok cw step.valid code step.old step.extends_old
    exact ⟨w,cw,below_trans_l O.order rb wp pr⟩
  · intro f u U f' u' U' ξ a b same
    obtain ⟨T,C,prev,cut,step⟩ := h.spliced a
    obtain ⟨T',C',prev',cut',step'⟩ := h.spliced b
    have early : CopyAt (pairs Z) π i ξ f u f' u' :=
      ⟨fun x xi => same.1 x (sub x xi),
        fun ζ k le lab ki => same.2 ζ k le lab (sub k ki)⟩
    exact step.table.local_iff step'.table (h.before.dep prev prev' early) (cut.same cut' early)

end Transition

end Erdos739.Direct.Ladder
