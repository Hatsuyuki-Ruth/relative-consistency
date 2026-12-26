module

public import Erdos739.LadderPolicy

@[expose] public section

/-! # Updating an entire table

C is the initial segment of indices on which the selected table V
is copied. At every other index apply the same ground function W to
the old column or to the empty set if there is no old column. -/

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

set_predicate Key / key_m (z T ξ f) in M :=
  ⟪entry_sat_l(ξ,f,T) ∨
    ((¬ ∃ g, entry_sat_l(ξ,g,T)) ∧ Formula.satisfies_extensionalEq_iff_eq(f,z))⟫

set_predicate Next / next_m (z C T V W ξ g) in M :=
  ⟪(ξ ∈ C ∧ entry_sat_l(ξ,g,V)) ∨
    (¬ ξ ∈ C ∧ ∃ f, Key(z,T,ξ,f) ∧ entry_sat_l(f,g,W))⟫

section
variable (I : 𝒞.Interpretation M)

set_predicate Updated / updated_m[𝒞] (z C T V W J U) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(U) ∧ Formula.satisfies_isDomain_iff(J,U) ∧
    ∀ ξ g, entry_sat_l(ξ,g,U) ↔ ξ ∈ J ∧ Next(z,C,T,V,W,ξ,g)⟫

end
variable {C C' T' U' : M.Domain}

theorem Key.eq (fn : M.IsSetFunction (pairs Z) T) (a : Key z T ξ f) (b : Key z T ξ g) : f = g := by
  rcases a with xf | ⟨no,eq⟩ <;> rcases b with xg | ⟨none,other⟩
  · exact fn.2 ξ f g xf xg
  · exact (none ⟨f,xf⟩).elim
  · exact (no ⟨g,xg⟩).elim
  · exact eq.trans other.symm

theorem Next.unique (old : M.IsSetFunction (pairs Z) T) (sel : M.IsSetFunction (pairs Z) V)
    (pick : M.IsSetFunction (pairs Z) W) (a : Next z C T V W ξ f) (b : Next z C T V W ξ g) : f = g := by
  rcases a with ⟨xc,xf⟩ | ⟨nc,u,xu,uf⟩ <;> rcases b with ⟨yes,xg⟩ | ⟨no,v,xv,vg⟩
  · exact sel.2 ξ f g xf xg
  · exact (no xc).elim
  · exact (nc yes).elim
  · exact pick.2 u f g uf (xv.eq old xu ▸ vg)

theorem update (pick : Policy Z setup p.graph q.graph t one W)
    (hp : p.Valid (pairs Z) setup H α) (hq : q.Valid (pairs Z) setup H α) (C : M.Domain) :
    ∃ U, Updated (pairs Z) setup.z C p.table q.table W q.support U := by
  have zf := ZFC.models_zf_l Z
  obtainₛ X,_im,U,fn,read := ⟪ξ ∈ q.support ↦ g |
    Next(setup.z,C,p.table,q.table,W,ξ,g)⟫ using (pairs Z)
  case total =>
    intro ξ xq
    by_cases copy : M.mem ξ C
    · obtain ⟨g,xg⟩ := (hq.family.2.1 ξ).mp xq
      exact ⟨g,.inl ⟨copy,xg⟩⟩
    by_cases present : ∃ f, Entry_d M ξ f p.table
    · obtain ⟨f,xf⟩ := present
      obtain ⟨g,fg⟩ := pick.total f (.inr (hp.family.2.2 ξ f xf))
      exact ⟨g,.inr ⟨copy,f,.inl xf,fg⟩⟩
    · obtain ⟨g,zg⟩ := pick.total setup.z (.inl rfl)
      exact ⟨g,.inr ⟨copy,setup.z,.inr ⟨present,rfl⟩,zg⟩⟩
  case unique => exact fun _ _ _ _ => Next.unique hp.family.1 hq.family.1 pick.fn
  exact ⟨U,fn.1,fn.2.1,read⟩

namespace Updated
variable (h : Updated (pairs Z) z C T V W J U)
include h

theorem eq (ext : Extensional M) (h' : Updated (pairs Z) z C T V W J U') : U = U' :=
  relation_eq ext h.1.1 h'.1.1 (fun ξ g => (h.2.2 ξ g).trans (h'.2.2 ξ g).symm)

theorem copied (copy : M.mem ξ C) (xj : M.mem ξ J) :
    Entry_d M ξ g U ↔ Entry_d M ξ g V := by
  refine (h.2.2 ξ g).trans ⟨?_,fun e => ⟨xj,.inl ⟨copy,e⟩⟩⟩
  exact fun e => (e.2.resolve_right (fun a => a.1 copy)).2

/-- If two histories agree on the old column and the copy decision at
its index, they agree on the new column. -/
theorem local_iff (h' : Updated (pairs Z) z C' T' V W J U')
    (same : ∀ f, Entry_d M ξ f T ↔ Entry_d M ξ f T')
    (copy : M.mem ξ C ↔ M.mem ξ C') (g : M.Domain) :
    Entry_d M ξ g U ↔ Entry_d M ξ g U' := by
  rw [h.2.2, h'.2.2]
  have key f : Key z T ξ f ↔ Key z T' ξ f :=
    or_congr (same f) (and_congr (not_congr (exists_congr same)) Iff.rfl)
  exact and_congr Iff.rfl (or_congr (and_congr copy Iff.rfl)
    (and_congr (not_congr copy) (exists_congr fun f => and_congr (key f) Iff.rfl)))

end Updated

end Erdos739.Direct.Ladder
