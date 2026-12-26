module

public import Erdos739.ClassificationRoot

@[expose] public section

/-! # Storing the permanently labelled columns and names

A column table is canonical after restriction to the nonzero conditions.
Replacement can therefore gather the triples (label, table, name) in one
set in the ground model. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate ReadsColumn / readsColumn_m[𝒞] (B z ξ F) in M using I :=
  ⟪relationSet(F) ∧ ∀ p f, entry_sat_l(p,f,F) ↔ p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧
    ∃ a K T, Prep.Triple(p,a,K,T) ∧ entry_sat_l(ξ,f,T)⟫

end

theorem ReadsColumn.unique (a : ReadsColumn (pairs Z) B z ξ F)
    (b : ReadsColumn (pairs Z) B z ξ G) : F = G :=
  relation_eq Z.1 a.1 b.1 (fun p f => (a.2 p f).trans (b.2 p f).symm)

theorem ReadsColumn.table (h : ReadsColumn (pairs Z) B z ξ F) : ColumnTable M B z ξ F := by
  intro p pb pn q qp f
  obtain ⟨a,code,_⟩ := qp
  refine (h.2 p f).trans ⟨?_,fun e => ⟨pb,pn,a,_,_,code,e⟩⟩
  rintro ⟨_,_,_,_,_,tri,e⟩
  exact (tri.unique code).2.2 ▸ e

theorem ReadsColumn.occurs (h : ReadsColumn (pairs Z) B z ξ F) (pb : M.mem p B) (pn : p ≠ z) :
    Occurs F p t c ↔ ColumnValue p ξ t c := by
  constructor
  · rintro ⟨f,pf,tc⟩
    obtain ⟨_,_,a,K,T,code,e⟩ := (h.2 p f).mp pf
    exact ⟨a,K,T,f,code,e,tc⟩
  · rintro ⟨a,K,T,f,code,e,tc⟩
    exact ⟨f,(h.2 p f).mpr ⟨pb,pn,a,K,T,code,e⟩,tc⟩

theorem readsColumn (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z) (ξ : M.Domain) :
    ∃ F, ReadsColumn (pairs Z) B setup.z ξ F := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨G,tab⟩ := O.column_table ok ξ
  obtainₛ A,read := ⟪p ∈ B | p ≠ setup.z⟫
  obtain ⟨F,rest⟩ := ZF.exists_restriction zf (pairs Z) G A
  refine ⟨F,rest.1,fun p f => (rest.2 p f).trans ⟨?_,?_⟩⟩
  · rintro ⟨pa,pf⟩
    obtain ⟨pb,pn⟩ := (read p).mp pa
    obtain ⟨q,qp,_⟩ := O.unpack pb pn
    have e := (tab p pb pn q qp f).mp pf
    obtain ⟨a,code,_⟩ := qp
    exact ⟨pb,pn,a,_,_,code,e⟩
  · rintro ⟨pb,pn,a,K,T,tri,e⟩
    obtain ⟨q,qp,_⟩ := O.unpack pb pn
    refine ⟨(read p).mpr ⟨pb,pn⟩,(tab p pb pn q qp f).mpr ?_⟩
    obtain ⟨_,code,_⟩ := qp
    exact (tri.unique code).2.2 ▸ e

structure Indexed (Z : M.Models ZFC) (B z N π slots : M.Domain) : Prop where
  read : ∀ {j F σ}, Slot (pairs Z) slots j F σ →
    ∃ ξ, Entry_d M ξ j π ∧ Entry_d M ξ σ N ∧ ReadsColumn (pairs Z) B z ξ F
  total : ∀ {ξ j}, Entry_d M ξ j π →
    ∃ F σ, Slot (pairs Z) slots j F σ ∧ Entry_d M ξ σ N ∧ ReadsColumn (pairs Z) B z ξ F

theorem index_columns (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    {Λ : M.Domain} (names : M.IsSequenceOfLength (pairs Z) setup.N Λ)
    (le : M.MemberSubset α Λ) (lab : Labelling (pairs Z) α setup.θ π) :
    ∃ slots, Indexed Z B setup.z setup.N π slots := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨K,dom,sub,_⟩ := lab.domain
  obtainₛ slots,im,_g,_fn,_rd := ⟪ξ ∈ K ↦ t | ∃ j F σ, entry_sat_l(ξ,j,π) ∧
    entry_sat_l(ξ,σ,setup.N) ∧ ReadsColumn(B,setup.z,ξ,F) ∧ Prep.Triple(t,j,F,σ)⟫ using (pairs Z)
  case total =>
    intro ξ xk
    obtain ⟨j,e⟩ := (dom ξ).mp xk
    obtain ⟨σ,xs⟩ := (names.2.2 ξ).mp (le ξ (sub ξ xk))
    obtain ⟨F,hf⟩ := readsColumn O ok ξ
    obtain ⟨t,code⟩ := Prep.Triple.exists zf j F σ
    exact ⟨t,j,F,σ,e,xs,hf,code⟩
  case unique =>
    rintro ξ _ _ _ ⟨j,F,σ,e,xs,hf,a⟩ ⟨i,G,τ,k,xt,hg,d⟩
    have ej := lab.1.2 ξ j i e k
    have es := names.2.1.2 ξ σ τ xs xt
    have ef := hf.unique hg
    subst i τ G
    exact a.eq Z.1 d
  refine ⟨slots,?_,?_⟩
  · rintro j F σ ⟨v,⟨t,outer,ts⟩,inner⟩
    obtain ⟨ξ,_,i,G,τ,k,xt,hg,d⟩ := (im t).mp ts
    obtain ⟨rfl,rfl,rfl⟩ := d.unique (show Prep.Triple t j F σ from ⟨v,outer,inner⟩)
    exact ⟨ξ,k,xt,hg⟩
  · intro ξ j e
    obtain ⟨σ,xs⟩ := (names.2.2 ξ).mp (le ξ (lab.2.1 ξ j e).1)
    obtain ⟨F,hf⟩ := readsColumn O ok ξ
    obtain ⟨t,code⟩ := Prep.Triple.exists zf j F σ
    have ts := (im t).mpr ⟨ξ,(dom ξ).mpr ⟨j,e⟩,j,F,σ,e,xs,hf,code⟩
    obtain ⟨v,outer,inner⟩ := code
    exact ⟨F,σ,⟨v,⟨t,outer,ts⟩,inner⟩,xs,hf⟩

end Erdos739.Direct.Classification
