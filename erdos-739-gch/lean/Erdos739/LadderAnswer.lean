module

public import Erdos739.LadderCopy

@[expose] public section

/-! # Reading a copied answer in the earlier order

If the entry at t equals the planned entry at y, then the step copied
through ξ. The initial segment already forces the required answer at t.
Use the complete projection after changing the check base to the one
used throughout the tower. -/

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

variable {C B' R' : M.Domain}

theorem projected_answer (O : Stage (pairs Z) setup H α B R)
    (P : Stage (pairs Z) setup H ξ B' R') (base : Base Z setup)
    (oa : M.IsOrdinal α) (xa : M.mem ξ α) (qe : q.Code e)
    (bb : M.mem b B) (eb : Below_d M B R setup.z e b)
    (name : Name_d M B' σ) (value : Nentry_d B R setup.z b σ t k e)
    (wb : M.mem w B') (wn : w ≠ setup.z) (cone : q.Cone (pairs Z) ξ w) :
    Nentry_d B' R' setup.z setup.b σ t k w := by
  have zf := ZFC.models_zf_l Z
  have sub := oa.transitive ξ xa
  obtain ⟨db,_,top⟩ := base.top O
  have entry := change_base O.order zf bb db eb ⟨eb.1,eb.2.1,top e eb.1⟩
    (O.name_inclusion P sub name) value
  obtain ⟨map,res⟩ := O.restriction P base (oa.mem xa) sub
  obtain ⟨u,eu⟩ := res.complete.total e eb.1 eb.2.1
  obtain ⟨_,_,ub,un,rel⟩ := (res.cut e u).mp eu
  obtain ⟨s,su,hs⟩ := P.unpack ub un
  have cut := (restricts_iff qe su).mp rel
  have wu := (P.cone_iff base.toValid cut hs su).mpr ⟨wb,wn,cone⟩
  exact keep_entry P.order zf (base.top P).1 name ub wu ((res.entry eu name).mp entry)

/-- The implication used in §7 on the new edge from t to y. It is
stated on the entire lower cone so it survives further strengthening. -/
theorem Splice.answer (h : Splice Z setup H α p q t one W C U)
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (qe : q.Code e) (bb : M.mem b B) (eb : Below_d M B R setup.z e b)
    (it : M.mem i setup.θ) (di : M.mem r.d i) (elig : r.Eligible (pairs Z) g v)
    (wit : r.Witness (pairs Z) B R setup.z b τ P setup.L slots t e)
    (cut : Region (pairs Z) α π i f u g v C) (odd : ¬ M.mem one setup.E)
    (af : Entry_d M a f P) (lab : Entry_d M ξ j π) (jc : Entry_d M j c f)
    (jk : Entry_d M j k u) (xF : Entry_d M ξ F U) (tc : Entry_d M t c F)
    (slot : AtStage H ξ B' R') (xs : Entry_d M ξ σ setup.N) :
    M.mem j r.d ∧ ∀ w, M.mem w B' → w ≠ setup.z →
      (State.mk q.graph q.support U).Cone (pairs Z) ξ w →
        Nentry_d B' R' setup.z setup.b σ t k w := by
  have xa := (data.label.2.1 ξ j lab).1
  obtain ⟨G,σ',tag,name,tab⟩ := data.indexed.total lab
  have eq := names.1.2.1.2 ξ σ' σ name xs
  subst σ'
  have col := O.column_order base.toValid xa tab.table
  have ce := (profiles.1.row af).output_mem_of_pairMember jc
  have select := (h.at_top xF).resolve_left fun atOne =>
    odd ((h.family.2.2 ξ F xF).1.1.2 t c one tc atOne ▸ ce)
  have occ := (tab.table.occurs eb.1 eb.2.1 qe).mpr ⟨F,select.2,tc⟩
  obtain ⟨_,jd,entry⟩ := copied_entry Z.1 base.params.theta.1 profiles col eb.1 eb.2.1
    it di elig wit tag lab af jc jk (.inr ⟨((cut ξ).mp select.1).2,occ⟩)
  refine ⟨jd,fun w wb wn cone => ?_⟩
  obtain ⟨_,_,_,_,fn⟩ := names.2 ξ σ xs B' R' slot
  exact projected_answer O (tower.sound slot) base oa xa qe bb eb fn.2.2.1 entry wb wn
    (cone.weaken (Q.State.Extends.refl _ _) (h.below select.1))

end Erdos739.Direct.Ladder
