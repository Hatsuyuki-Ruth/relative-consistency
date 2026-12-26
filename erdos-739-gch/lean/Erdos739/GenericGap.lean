module

public import Erdos739.DirectConstruction

@[expose] public section

/-! # The chromatic number of the generic graph

The lower bound works at every stage. The bookkeeping at the last
stage gives the gap and Corollary 7 for the same graph. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

section
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {d : Setup M}
  {Λ H α B R T S P D : M.Domain} {G : M.Domain → Prop}

/-- The end of §7 applies even if some final maps have no earlier names
at this stage. It determines the chromatic number of the generic graph. -/
theorem stage_chromatic (base : Base Z d)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
    (tower : Tower Z d Λ H) (listed : Listed Z d Λ H)
    (slot : AtStage H α B R) (tables : GraphTables M B d.z T S)
    (profiles : Profiles (pairs Z) P d.L d.θ d.E) (diamond : FunctionalDiamond (pairs Z) D d.θ)
    (run : Run M B R d.z G) {A E : run.N.Domain}
    (read : run.Reads T A) (sym : Symmetrizes (pairs run.extZ) A E)
    (graph : Graph (pairs run.extZ) (run.j d.L) E) :
    chromatic run.extZ graph = run.j d.L := by
  have oa := tower.ordinal hart.1 slot
  have sub : M.MemberSubset α Λ := by
    obtain ⟨β,succ,seq⟩ := tower.seq
    obtain ⟨w,aw,_⟩ := slot
    rcases (succ α).mp ((seq.2.2 _).mpr ⟨w,aw⟩) with lt | eq
    · exact hart.1.transitive α lt
    · exact fun i hi => (eq i).mp hi
  have dense := (tower.sound slot).hitDensity base gch oa sub tower listed tables profiles diamond
  have cards := ((lemmaFive base.toValid hart tower gch slot).2.2 G run).2.1
  have hl := run.hartogs base.params.theta.1 base.params.lambda
    (cards _ (base.params.lambda.isCardinal (ZFC.models_zf_l Z) _))
  exact (hits_iff_chromatic_eq run.extZ graph hl).mp (sym.hits (run.hits read dense))

end

variable {M : Structure.{0}} {r : Ready M} {d : Setup M}
  {Λ H B R T S P D : M.Domain} {G : M.Domain → Prop}

/-- The witness, its lower bound, the dichotomy for subgraph
chromatic numbers, and the bounded-ladder corollary. -/
theorem FinalOrder.gap (final : FinalOrder r d Λ H B R T S)
    (profiles : Profiles (pairs r.zfc) P d.L d.θ d.E)
    (diamond : FunctionalDiamond (pairs r.zfc) D d.θ)
    (run : Run M B R d.z G) :
    let I := pairs run.extZ
    let w := run.j d.ω
    let t := run.j d.θ
    let l := run.j d.L
    run.N.IsOmega w ∧ run.N.IsHartogsNumber I t w ∧ run.N.IsHartogsNumber I l t ∧
    ∃ A E, run.Reads T A ∧ Symmetrizes I A E ∧ ∃ graph : Graph I l E,
      TriangleFree I E ∧ LadderShape I l E t ∧ chromatic run.extZ graph = l ∧
      (∀ W F, Subgraph I l E W F → Colourable I W F t → Colourable I W F w) ∧
      (∀ W F, ∀ sub : Subgraph I l E W F, chromatic run.extZ sub.2.2 ≠ t) ∧
      (∀ W F, ∀ sub : Subgraph I l E W F,
        Colourable I W F w ∨ chromatic run.extZ sub.2.2 = l) ∧
      (∀ W F, Subgraph I l E W F → BoundedEarlier I l F → Colourable I W F w) := by
  obtain ⟨hw,ht,hl,A,E,read,sym,graph,tri,shape,_,lower,omit',dichotomy⟩ :=
    final.generic_graph run
  have eq := stage_chromatic final.base r.gch final.hart final.tower final.listed
    final.slot final.tables profiles diamond run read sym graph
  exact ⟨hw,ht,hl,A,E,read,sym,graph,tri,shape,eq,lower,omit',dichotomy,
    fun _ _ => corollary7 (ZFC.models_zf_l run.extZ) hw ht hl shape lower⟩

end Erdos739.Direct
