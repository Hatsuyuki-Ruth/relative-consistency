module

public import Erdos739.LemmaFive
public import Erdos739.NameSelection

@[expose] public section

/-! # The final forcing and its generic graph through Section 4

No lower bound on the chromatic number is used here. For every subgraph
in the same extension we obtain the dichotomy between countable
colourability and chromatic number ℵ₂. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

variable {M : Structure.{0}}

/-- The completed direct order, with the graph tables for the final stage. -/
structure FinalOrder (r : Ready M) (d : Setup M) (Λ H B R T S : M.Domain) : Prop where
  base : Base r.zfc d
  hart : M.IsHartogsNumber (pairs r.zfc) Λ d.L
  tower : Tower r.zfc d Λ H
  listed : Listed r.zfc d Λ H
  slot : AtStage H Λ B R
  tables : GraphTables M B d.z T S
  graph : GraphOrder r.zfc B R d.z d.L d.θ T S
  book : Bookkeeping M B R d.z d.L d.θ d.ω T

variable {r : Ready M} {d : Setup M} {ω θ L E Λ H B R T S : M.Domain}

theorem final_order (r : Ready M) (params : Prep.Parameters (pairs r.zfc) ω θ L E) :
    ∃ z b N Λ H B R T S, FinalOrder r ⟨ω,θ,L,E,z,b,N⟩ Λ H B R T S := by
  obtain ⟨Λ,hart⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l r.zfc) (pairs r.zfc) L
  obtain ⟨z,b,all⟩ := common_base params
  obtain ⟨N,H,tower,listed,cover⟩ := nameSelection M r ω θ L E Λ z b params hart all
  obtain ⟨B,R,slot,O⟩ := tower.has Λ (.inl rfl)
  obtain ⟨T,S,tables,graph,_⟩ := O.graph_tables (all N).toValid
  exact ⟨z,b,N,Λ,H,B,R,T,S,all N,hart,tower,listed,slot,tables,graph,
    O.bookkeeping (all N) tower hart.1 tables (cover B R slot)⟩

namespace FinalOrder
variable (final : FinalOrder r d Λ H B R T S) {G : M.Domain → Prop} (run : Run M B R d.z G)
include final

theorem cardinals :
    run.N.IsCardinal (pairs run.extZ) (run.j d.θ) ∧
    run.N.IsCardinal (pairs run.extZ) (run.j d.L) ∧
    run.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) := by
  have zf := ZFC.models_zf_l r.zfc
  obtain ⟨gch,cards,_⟩ :=
    (lemmaFive final.base.toValid final.hart final.tower r.gch final.slot).2.2 G run
  exact ⟨cards _ (final.base.params.theta.isCardinal zf _),
    cards _ (final.base.params.lambda.isCardinal zf _),gch⟩

/-- The relation E is the symmetrization of the actual generic union.
The subgraphs can have new vertex sets and new edge sets. -/
theorem generic_graph :
    let I := pairs run.extZ
    let w := run.j d.ω
    let t := run.j d.θ
    let l := run.j d.L
    run.N.IsOmega w ∧ run.N.IsHartogsNumber I t w ∧ run.N.IsHartogsNumber I l t ∧
    ∃ A E, run.Reads T A ∧ Symmetrizes I A E ∧ Graph I l E ∧ TriangleFree I E ∧
      LadderShape I l E t ∧ Columns I l E t w ∧
      (∀ W D, Subgraph I l E W D → Colourable I W D t → Colourable I W D w) ∧
      (∀ W D, ∀ sub : Subgraph I l E W D, chromatic run.extZ sub.2.2 ≠ t) ∧
      (∀ W D, ∀ sub : Subgraph I l E W D,
        Colourable I W D w ∨ chromatic run.extZ sub.2.2 = l) := by
  have zf := ZFC.models_zf_l r.zfc
  have ext := ZFC.models_zf_l run.extZ
  have par := final.base.params
  obtain ⟨tc,lc,_⟩ := final.cardinals run
  have hw := run.omega par.omega
  have ht := run.hartogs (par.omega.isOrdinal (ZF.modelsKP zf)) par.theta tc
  have hl := run.hartogs par.theta.1 par.lambda lc
  have ow := hw.isOrdinal (ZF.modelsKP ext)
  have wt := mem_hartogs ext ow ht
  have tl := mem_hartogs zf par.theta.1 par.lambda
  have wl := par.lambda.1.transitive d.θ tl d.ω (par.omega_lt zf)
  obtain ⟨A,_,read,data⟩ := run.graph_union par.lambda.1 final.graph
  obtain ⟨E,graph,sym⟩ := Labelled.symmetrize ext hl.1 data.1
  have cols := sym.columns (run.columns read (par.lambda.1.transitive _ wl)
    final.graph.edges final.book)
  refine ⟨hw,ht,hl,A,E,read,sym,graph,data.triangleFree ext hl.1 sym,data.shape ext hl.1 sym,
    cols,(columns_iff ext graph wt).mp cols,(columns_iff_omit run.extZ graph ow ht).mp cols,?_⟩
  intro W D sub
  have bound := (sub.2.2.colourable_self ext).mono ext
    (ZF.exists_inclusionInjection ext (pairs run.extZ) sub.1)
  rcases colourable_or_chromatic_eq run.extZ sub.2.2 hl bound with col | eq
  · exact .inl (cols.lower ext wt sub col)
  · exact .inr ((chromatic_eq_iff run.extZ sub.2.2 lc).mpr eq)

end FinalOrder

end Erdos739.Direct
