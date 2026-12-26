module

public import Erdos739.LadderUpdate

@[expose] public section

/-! # Legality of the successor step

On the copied initial segment the lower cone agrees with the selected
condition. Elsewhere a same-colour edge must be old, so the transfer
lemma for (4) applies. -/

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

variable {C : M.Domain}

structure Splice (Z : M.Models ZFC) (setup : Setup M) (H α : M.Domain)
    (p q : State M) (t one W C U : M.Domain) : Prop where
  ok : setup.Valid Z
  old : p.Valid (pairs Z) setup H α
  sel : q.Valid (pairs Z) setup H α
  graph : q.graph.Extends (pairs Z) p.graph
  support : M.MemberSubset p.support q.support
  initial : ∀ {ξ ζ}, M.mem ξ C → M.mem ζ ξ → M.mem ζ C
  compatible : ∀ ξ, M.mem ξ C → ∀ f, Entry_d M ξ f p.table →
    ∃ g, Entry_d M ξ g q.table ∧ M.IsRestrictionOf (pairs Z) f g p.graph.length
  pick : Policy Z setup p.graph q.graph t one W
  table : Updated (pairs Z) setup.z C p.table q.table W q.support U

namespace Splice
variable (h : Splice Z setup H α p q t one W C U)
include h

theorem family : Family (pairs Z) setup.ω setup.E q.graph.length q.graph.records q.support U := by
  refine ⟨h.table.1,h.table.2.1,?_⟩
  intro ξ g xg
  rcases ((h.table.2.2 ξ g).mp xg).2 with ⟨_,e⟩ | ⟨_,_,_,fg⟩
  · exact h.sel.family.2.2 ξ g e
  · exact (h.pick.spec fg).1

theorem extends_old : (State.mk q.graph q.support U).Extends (pairs Z) p := by
  refine ⟨h.graph,fun ξ f xf => ?_⟩
  have xq := h.support ξ ((h.old.family.2.1 ξ).mpr ⟨f,xf⟩)
  by_cases copy : M.mem ξ C
  · obtain ⟨g,xg,rest⟩ := h.compatible ξ copy f xf
    exact ⟨g,(h.table.copied copy xq).mpr xg,rest⟩
  · have col : OldColumn (pairs Z) setup.ω setup.E p.graph.length p.graph.records f :=
      h.old.family.2.2 ξ f xf
    obtain ⟨g,fg⟩ := h.pick.total f (.inr col)
    exact ⟨g,(h.table.2.2 ξ g).mpr ⟨xq,.inr ⟨copy,f,.inl xf,fg⟩⟩,
      ((h.pick.spec fg).2.2.2 (col.nz h.ok h.old.graph)).1⟩

theorem below (copy : M.mem ξ C) :
    PreservesBelow (pairs Z) q.graph.length ξ q.table U := by
  intro ζ zx f zf
  have zq := (h.sel.family.2.1 ζ).mpr ⟨f,zf⟩
  exact ⟨f,(h.table.copied (h.initial copy zx) zq).mpr zf,
    self_rest (h.sel.family.2.2 ζ f zf).1⟩

theorem inherited (nc : ¬ M.mem ξ C) (xg : Entry_d M ξ g U)
    (edge : Entry_d M x y q.graph.graph) (eq : SameValue (pairs Z) g x y) :
    ∃ f, Entry_d M ξ f p.table ∧ SameValue (pairs Z) f x y := by
  obtain ⟨_,f,key,fg⟩ := ((h.table.2.2 ξ g).mp xg).2.resolve_left (fun a => nc a.1)
  have spec := h.pick.spec fg
  have nz : f ≠ setup.z := fun ez => spec.2.2.1 ez x y edge eq
  have xf := key.resolve_right (fun a => nz a.2)
  obtain ⟨rest,proper⟩ := spec.2.2.2 nz
  have yp : M.mem y p.graph.length := Classical.byContradiction fun n => proper x y n edge eq
  have xp := (h.ok.params.lambda.1.mem h.old.graph.1).transitive y yp x
    (h.sel.graph.ladders.1 x y edge).2.1
  obtain ⟨c,xc,yc⟩ := eq
  exact ⟨f,xf,c,(rest.2 x c).mpr ⟨xp,xc⟩,(rest.2 y c).mpr ⟨yp,yc⟩⟩

theorem valid : (State.mk q.graph q.support U).Valid (pairs Z) setup H α := by
  refine ⟨h.sel.graph,h.sel.sub,h.sel.small,h.family,?_⟩
  intro ξ g xg x y edge same B R τ stage name v vb vn cone
  by_cases copy : M.mem ξ C
  · have xq := (h.family.2.1 ξ).mpr ⟨g,xg⟩
    have xe := (h.table.copied copy xq).mp xg
    exact h.sel.rule ξ g xe x y edge same B R τ stage name v vb vn
      (State.Cone.weaken (q := ⟨q.graph,q.support,U⟩) cone (Q.State.Extends.refl _ _) (h.below copy))
  exact h.old.transfer h.extends_old edge (h.inherited copy xg edge same) stage name vb vn cone

/-- This dichotomy is also what is needed to check omission at a limit. -/
theorem at_top (xg : Entry_d M ξ g U) :
    Entry_d M t one g ∨ (M.mem ξ C ∧ Entry_d M ξ g q.table) := by
  rcases ((h.table.2.2 ξ g).mp xg).2 with cp | ⟨_,_,_,fg⟩
  · exact .inr cp
  · exact .inl (h.pick.spec fg).2.1

end Splice

end Erdos739.Direct.Ladder
