module

public import Erdos739.LadderTop

@[expose] public section

/-! # Prescribing 1 at the new top

For a missing column, start with the empty map at the empty cut.
For an existing column use the successor-length omission theorem.
The same extension lemma then enforces the prescription in both cases. -/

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

section
variable (I : 𝒞.Interpretation M)

set_predicate OldColumn / oldColumn_m[𝒞] (ω E ρ D f) in M using I :=
  ⟪functionFromTo(f,ρ,ω) ∧ Q.OmitsRecords(ω,E,f,ρ,D)⟫

set_predicate Prescribe / prescribe_m[𝒞] (ω E z ρ β G D t one f g) in M using I :=
  ⟪OldColumn(ω,E,β,D,g) ∧ entry_sat_l(t,one,g) ∧
    (Formula.satisfies_extensionalEq_iff_eq(f,z) → Q.Proper(G,g)) ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(f,z) →
      Formula.satisfies_isRestriction_iff(f,g,ρ) ∧ Q.ProperNew(G,ρ,g))⟫

end

theorem OldColumn.nz (col : OldColumn (pairs Z) setup.ω setup.E A.length A.records f)
    (ok : setup.Valid Z) (ha : A.Valid (pairs Z) setup.ω setup.θ setup.L) : f ≠ setup.z := by
  obtain ⟨x,succ⟩ := ha.2.1
  obtain ⟨_,_,t,_,tf⟩ := col.1.2.2 x succ.predecessor_mem
  exact fun eq => ok.zero t (eq ▸ tf)

theorem prescribe (ok : setup.Valid Z)
    (ha : A.Valid (pairs Z) setup.ω setup.θ setup.L)
    (hb : A'.Valid (pairs Z) setup.ω setup.θ setup.L) (le : A'.Extends (pairs Z) A)
    (top : Above A.length t A') (ow : M.mem one setup.ω)
    (prev : f = setup.z ∨ OldColumn (pairs Z) setup.ω setup.E A.length A.records f) :
    ∃ g, Prescribe (pairs Z) setup.ω setup.E setup.z A.length A'.length
      A'.graph A'.records t one f g := by
  have zf := ZFC.models_zf_l Z
  have ob := ok.params.lambda.1.mem hb.1
  obtain ⟨tb,_,nt,free⟩ := top.spacing ok hb
  rcases prev with eq | col
  · subst f
    have oz := KP.ordinal_of_transitive_l (ZF.modelsKP zf) (A := setup.z)
      (fun x hx => (ok.zero x hx).elim) (fun x hx => (ok.zero x hx).elim)
    have fn : M.IsSetFunctionFromTo (pairs Z) setup.z setup.z setup.ω := by
      have no x c : ¬ Entry_d M x c setup.z := fun ⟨v,_,vz⟩ => ok.zero v vz
      exact ⟨⟨fun x hx => (ok.zero x hx).elim,fun x c _ xc => (no x c xc).elim⟩,
        fun x => iff_of_false (ok.zero x) (fun ⟨c,xc⟩ => no x c xc),
        fun x hx => (ok.zero x hx).elim⟩
    have om : Q.OmitsTests (pairs Z) setup.ω setup.E setup.z setup.z A'.graph A'.records := by
      intro _ _ _ n nw
      obtain ⟨c,cw,nc,odd⟩ := Q.odd_above zf ok.params nw
      exact ⟨c,cw,nc,odd,fun x _ xz => (ok.zero x xz).elim⟩
    obtain ⟨g,hg,_,proper,omit',atTop⟩ := Q.lemmaThree_ii ok.params hb oz ob
      (fun x hx => (ok.zero x hx).elim) (fun _ => id) fn om ow
      (d := t) (fun _ ex => by obtain ⟨x,xz,_⟩ := ex.2; exact ok.zero x xz)
    exact ⟨g,⟨hg,fun y _ U row => omit' y U (.inr row)⟩,atTop tb (ok.zero t),
      fun _ x y => proper x y (ok.zero y),fun ne => (ne rfl).elim⟩
  · have oa := ok.params.lambda.1.mem ha.1
    obtain ⟨δ,succ⟩ := ha.2.1
    have om := (Q.lemmaThree_iii ok.params ha hb le oa succ (fun _ => id) col.1).mpr
      ((ha.omits_iff ok.params oa succ col.1).mpr col.2)
    obtain ⟨g,hg,rest,proper,omit',atTop⟩ := Q.lemmaThree_ii ok.params hb oa ob le.1
      (fun _ => id) col.1 om ow (d := t) (fun _ => free)
    exact ⟨g,⟨hg,fun y _ U row => omit' y U (.inr row)⟩,atTop tb nt,
      fun eq => (col.nz ok ha eq).elim,fun _ => ⟨rest,proper⟩⟩

end Erdos739.Direct.Ladder
