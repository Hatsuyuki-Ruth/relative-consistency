module

public import Erdos739.RealizationAnswers

@[expose] public section

/-! # What persists after a column has been installed -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {𝒞 : OrderedPairConvention} {p q : State M} {A' : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ η ρ i T V K₀ t a f u v e : M.Domain}

section
variable (I : 𝒞.Interpretation M)

/-- Each column may use its own completion of the guesses through ξ.
Only the entries forced through ξ matter. -/
set_predicate Installed / installed_m[𝒞] (θ B R z b N π δ F f e T ξ) in M using I :=
  ⟪∃ η u g, Formula.satisfies_isSuccessor_iff(η,ξ) ∧ functionFromTo(u,θ,θ) ∧
    Follows(B,R,z,b,N,π,δ,η,e,u) ∧ entry_sat_l(ξ,g,T) ∧
    (∀ x c, Cell(F,f,u,ξ,x,c) → entry_sat_l(x,c,g)) ∧
    (∀ j c, entry_sat_l(ξ,j,π) → entry_sat_l(j,c,f) → entry_sat_l(δ,c,g))⟫

end

structure Prefix (Z : M.Models ZFC) (setup : Setup M)
    (H B R π δ F f K : M.Domain) (A : Q.State M) (η e : M.Domain) (p : State M) : Prop where
  code : p.Code e
  valid : p.Valid (pairs Z) setup H η
  graph : p.graph.Extends (pairs Z) A
  done : ∀ ξ, M.mem ξ η → M.mem ξ K →
    Installed (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f e p.table ξ

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

theorem pos (cp : p.Code e) (hp : p.Valid (pairs Z) setup H η)
    (sub : M.MemberSubset η α) : M.mem e B ∧ e ≠ setup.z :=
  run.stage.pack run.base.toValid cp (hp.incl sub)

theorem keep_installed
    (hp : p.Valid (pairs Z) setup H α) (cp : p.Code e)
    (hq : q.Valid (pairs Z) setup H α) (cq : q.Code v) (le : q.Extends (pairs Z) p)
    (ins : Installed (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f e p.table ξ) :
    Installed (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f v q.table ξ := by
  obtain ⟨η,u,g,succ,hu,answers,xg,old,last⟩ := ins
  obtain ⟨G,xG,rest⟩ := le.2 _ _ xg
  have eb := (run.stage.pack run.base.toValid cp hp).1
  have ve := run.stage.below run.base.toValid cq hq cp hp le
  exact ⟨η,u,G,succ,hu,run.follows_lower eb ve answers,xG,
    fun x c cell => ((rest.2 _ _).mp (old x c cell)).2,
    fun j c lab jc => ((rest.2 _ _).mp (last j c lab jc)).2⟩

variable (pre : Prefix Z setup H B R π δ F f K A η e p)
include pre

theorem known : Known setup B R π δ η e := by
  intro ξ xe j xj
  obtain ⟨_,u,_,succ,hu,answers,_⟩ := pre.done ξ xe (run.labelled xj)
  obtain ⟨σ,xs⟩ := run.name_at (run.label.2.1 _ _ xj).1
  obtain ⟨k,kt,jk⟩ := hu.2.2 _ (run.label.2.1 _ _ xj).2
  exact ⟨k,kt,ξ,xe,σ,xj,xs,answers ξ succ.predecessor_mem j σ k xj xs jk⟩

theorem prefix_lower (sub : M.MemberSubset η α) (hq : q.Valid (pairs Z) setup H η)
    (cq : q.Code v) (le : q.Extends (pairs Z) p) :
    Prefix Z setup H B R π δ F f K A η v q :=
  ⟨cq,hq,le.1.trans pre.graph,fun ξ xe xk =>
    run.keep_installed (pre.valid.incl sub) pre.code (hq.incl sub) cq le (pre.done ξ xe xk)⟩

/-- Every completion consistent with the decisions made so far gives
the same earlier tables. No choice of future answers is needed. -/
theorem preserves (ord : M.IsOrdinal η) (af : Entry_d M a f P) (sub : M.MemberSubset η α)
    (cover : M.MemberSubset η ρ)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (answers : Follows B R setup.z setup.b setup.N π δ ρ e u)
    (out : At F i t A' K₀ V) (row : RowAt V f u T) :
    PreservesBelow (pairs Z) A'.length η T p.table := by
  intro ξ xe g xg
  have old := run.h.valid out row
  have xk := (run.bd.support ξ).mpr ⟨_,_,_,_,_,out,(old.family.2.1 _).mpr ⟨_,xg⟩⟩
  obtain ⟨ζ,v,G,succ,hv,follow,xG,cell,_⟩ := pre.done ξ xe xk
  obtain ⟨eb,en⟩ := run.pos pre.code pre.valid sub
  have le : M.MemberSubset ζ ρ := by
    intro l lz
    apply cover
    rcases (succ l).mp lz with lx | eq
    · exact ord.transitive ξ xe l lx
    · exact (Z.1.eq_of_same_members l ξ eq).symm ▸ xe
  have same := run.same_answers eb en hv hu follow answers le succ f
  have rev : CopyAt (pairs Z) π setup.θ ξ f u f v :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ h lab jt c => (same.2 _ _ h lab jt c).symm⟩
  have keep {x c} (xc : Entry_d M x c g) : Entry_d M x c G :=
    cell x c (run.h.cell_of_visible rev run.all af hv
      (cell_iff.mpr ⟨i,t,_,_,_,T,g,out,row,xg,xc⟩))
  have fn := (old.family.2.2 _ _ xg).1
  refine ⟨G,xG,fn.1.1,fun x c => ⟨fun xc => ⟨fn.input_mem_of_pairMember xc,keep xc⟩,?_⟩⟩
  rintro ⟨xa,xc⟩
  obtain ⟨k,_,xk'⟩ := fn.2.2 x xa
  exact (pre.valid.family.2.2 _ _ xG).1.1.2 _ _ _ (keep xk') xc ▸ xk'

end Run

end Erdos739.Direct.Ladder
