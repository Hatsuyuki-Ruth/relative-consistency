module

public import Erdos739.LadderValid

@[expose] public section

/-! # Copying in stage order at a selected step of §6

Separate the order of stages from the order of their labels. For a
fixed pair of histories the copied region is an initial segment of α,
possibly empty or all of α. -/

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

variable {C C' T' U' f' u' : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Region / region_m[𝒞] (α π i f u g v C) in M using I :=
  ⟪∀ ξ, ξ ∈ C ↔ ξ ∈ α ∧ CopyAt(π,i,ξ,f,u,g,v)⟫

end

theorem region (Z : M.Models ZFC) (α π i f u g v : M.Domain) :
    ∃ C, Region (pairs Z) α π i f u g v C := by
  have zf := ZFC.models_zf_l Z
  obtainₛ C,spec := ⟪ξ ∈ α | CopyAt(π,i,ξ,f,u,g,v)⟫ using (pairs Z)
  exact ⟨C,spec⟩

theorem Region.initial (cut : Region (pairs Z) α π i f u g v C)
    (oa : M.IsOrdinal α) (xc : M.mem ξ C) (zx : M.mem ζ ξ) : M.mem ζ C := by
  obtain ⟨xa,copy⟩ := (cut ξ).mp xc
  exact (cut ζ).mpr ⟨oa.transitive ξ xa ζ zx,copy.earlier (oa.mem xa) zx⟩

theorem Region.same (cut : Region (pairs Z) α π i f u g v C)
    (cut' : Region (pairs Z) α π i f' u' g v C')
    (agree : CopyAt (pairs Z) π i ξ f u f' u') :
    M.mem ξ C ↔ M.mem ξ C' := by
  refine (cut ξ).trans (Iff.trans (and_congr Iff.rfl ?_) (cut' ξ).symm)
  have prof : AgreeBelow (pairs Z) f g i ↔ AgreeBelow (pairs Z) f' g i := by
    constructor
    · exact fun a j ji c => (agree.1 j ji c).symm.trans (a j ji c)
    · exact fun a j ji c => (agree.1 j ji c).trans (a j ji c)
  exact (copyAt_iff (f := f) (g := g) (v := v) agree.2).trans (and_congr prof Iff.rfl)

/-- Compare the old history p with the selected history s. Their
graphs and supports agree. Column agreement is needed only at stages
where copying is permitted. -/
theorem copy_step (ok : setup.Valid Z) (oa : M.IsOrdinal α)
    (hp : p.Valid (pairs Z) setup H α) (hs : s.Valid (pairs Z) setup H α)
    (hq : q.Valid (pairs Z) setup H α) (ext : q.Extends (pairs Z) s)
    (graph : p.graph = s.graph) (supp : p.support = s.support)
    (dep : ∀ ξ, CopyAt (pairs Z) π i ξ f u g v →
      ∀ F, Entry_d M ξ F p.table ↔ Entry_d M ξ F s.table)
    (pick : Policy Z setup p.graph q.graph t one W)
    (cut : Region (pairs Z) α π i f u g v C)
    (upd : Updated (pairs Z) setup.z C p.table q.table W q.support U) :
    Splice Z setup H α p q t one W C U := by
  refine ⟨ok,hp,hq,graph.symm ▸ ext.1,supp.symm ▸ ext.support hs hq,cut.initial oa,?_,pick,upd⟩
  intro ξ xc F xf
  obtain ⟨G,xg,rest⟩ := ext.2 ξ F ((dep ξ ((cut ξ).mp xc).2 F).mp xf)
  exact ⟨G,xg,graph.symm ▸ rest⟩

theorem idle_step (ok : setup.Valid Z) (hp : p.Valid (pairs Z) setup H α)
    (hq : q.Valid (pairs Z) setup H α) (le : q.graph.Extends (pairs Z) p.graph)
    (sub : M.MemberSubset p.support q.support)
    (pick : Policy Z setup p.graph q.graph t one W)
    (upd : Updated (pairs Z) setup.z setup.z p.table q.table W q.support U) :
    Splice Z setup H α p q t one W setup.z U :=
  ⟨ok,hp,hq,le,sub,fun {_ _} xc => (ok.zero _ xc).elim,
    fun _ xc => (ok.zero _ xc).elim,pick,upd⟩

namespace Splice
variable (h : Splice Z setup H α p q t one W C U)
include h

/-- A history with both selected prefixes takes exactly the selected
extension, even when the full profile and answer differ later on. -/
theorem full_copy (cut : Region (pairs Z) α π i f u g v C)
    (pf : AgreeBelow (pairs Z) f g i) (ans : AgreeBelow (pairs Z) u v i) :
    U = q.table := by
  have cp ξ (xa : M.mem ξ α) := (cut ξ).mpr ⟨xa,pf,fun _ j _ _ ji => ans j ji⟩
  apply relation_eq Z.1 h.table.1.1 h.sel.family.1.1
  intro ξ F
  constructor
  · intro xf
    have xq := (h.family.2.1 ξ).mpr ⟨F,xf⟩
    exact (h.table.copied (cp ξ (h.sel.sub ξ xq)) xq).mp xf
  · intro xf
    exact (h.table.copied (cp ξ (h.sel.idx xf)) ((h.sel.family.2.1 ξ).mpr ⟨F,xf⟩)).mpr xf

/-- Part (ii) of the selected step, including the permanent indices. -/
theorem limited (even : ∀ ξ, M.mem ξ p.support → ∃ F k, Entry_d M ξ F q.table ∧
    M.mem k setup.E ∧ Entry_d M t k F)
    (xp : M.mem ξ p.support) (xg : Entry_d M ξ g U) (tc : Entry_d M t c g) :
    c = one ∨ M.mem c setup.E := by
  have fn := (h.family.2.2 ξ g xg).1.1
  rcases h.at_top xg with val | ⟨_,sel⟩
  · exact .inl (fn.2 t c one tc val)
  obtain ⟨F,k,xf,ke,tk⟩ := even ξ xp
  have eq := h.sel.family.1.2 ξ F g xf sel
  subst F
  exact .inr (fn.2 t k c tk tc ▸ ke)

end Splice

end Erdos739.Direct.Ladder
