module

public import Erdos739

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project Erdos739

/-- Expanding the target identifies both theories and the sentence we negate. -/
example : RelativeConsistency ↔
    (Consistent ZFC → Consistent
      (fun t => (ZFC t ∨ t = gch_sentence_l kpair_convention_l) ∨
        t = (⟨.neg Galvin.formula, Galvin.freeClosed⟩ : Sentence))) := Iff.rfl

#print Erdos739.RelativeConsistency
#print Erdos739.CounterTheory
#print Erdos739.GalvinIn
#check Erdos739.relativeConsistency_iff_not_derives
#check Erdos739.relativeConsistency_iff_countermodel
#check Erdos739.Forcing.relativeConsistency_iff_over_gch
#check Erdos739.Forcing.relativeConsistency_of_two_stages

#print axioms Erdos739.RelativeConsistency
#print axioms Erdos739.subgraph_iff
#print axioms Erdos739.exists_chromatic
#print axioms Erdos739.satisfies_galvin_iff
#print axioms Erdos739.counterTheory_iff
#print axioms Erdos739.relativeConsistency_iff_countermodel
#print axioms Erdos739.relativeConsistency_iff_not_derives
#print axioms Erdos739.gap_refutes_galvin
#print axioms Erdos739.relativeConsistency_of_gap
#print axioms Erdos739.Forcing.consistent_base
#print axioms Erdos739.Forcing.relativeConsistency_iff_over_gch
#print axioms Erdos739.Forcing.sentence_of_forced
#print axioms Erdos739.Forcing.relativeConsistency_of_two_stages

/-- Regression check for the full graph assertion in the final model. -/
example {M : Structure} (Z : M.Models ZFC) :
    M.SatisfiesSentence TheoremOneGraph ↔
      ∃ ω θ L E, M.IsOmega ω ∧ M.IsHartogsNumber (pairs Z) θ ω ∧
        M.IsHartogsNumber (pairs Z) L θ ∧ Graph (pairs Z) L E ∧
        TriangleFree (pairs Z) E ∧ LadderShape (pairs Z) L E θ ∧
        ChromaticEq (pairs Z) L E L ∧ ∀ W D, Subgraph (pairs Z) L E W D →
          Colourable (pairs Z) W D θ → Colourable (pairs Z) W D ω :=
  satisfies_theoremOne_iff Z

example : Forcing.Prepare → Forcing.Build → RelativeConsistency :=
  Forcing.relativeConsistency

#print Erdos739.TheoremOneIn
#print Erdos739.PreparedIn
#check Erdos739.double_successor_iff
#check Erdos739.corollary7
#check Erdos739.Forcing.Run.theoremOne
#check Erdos739.Forcing.theoremOneConsistency
#check Erdos739.Forcing.relativeConsistency

#print axioms Erdos739.columns_iff
#print axioms Erdos739.double_successor_iff
#print axioms Erdos739.Columns.small
#print axioms Erdos739.gap_of_columns
#print axioms Erdos739.Spaced.unique_exceptional
#print axioms Erdos739.LadderData.triangleFree
#print axioms Erdos739.greedy_colourable
#print axioms Erdos739.bounded_ladder_embeds
#print axioms Erdos739.bounded_colourable
#print axioms Erdos739.corollary7
#print axioms Erdos739.theoremOne_of_ladders
#print axioms Erdos739.gap_of_theoremOne
#print axioms Erdos739.prepared_iff
#print axioms Erdos739.Profiles.before_split
#print axioms Erdos739.schedule_after
#print axioms Erdos739.schedule_unique
#print axioms Erdos739.Forcing.CopyAt.earlier
#print axioms Erdos739.Forcing.update_independent
#print axioms Erdos739.Forcing.copied_entry
#print axioms Erdos739.Forcing.Projection.generic
#print axioms Erdos739.Forcing.Projection.restrict_decision
#print axioms Erdos739.Forcing.alternatives_hit
#print axioms Erdos739.Forcing.hitDensity_of_alternatives
#print axioms Erdos739.Forcing.Run.union_exists
#print axioms Erdos739.Forcing.Run.graph_union
#print axioms Erdos739.Forcing.Run.column_union
#print axioms Erdos739.Forcing.Run.hits
#print axioms Erdos739.Forcing.Run.columns
#print axioms Erdos739.Forcing.Run.hartogs
#print axioms Erdos739.Forcing.Run.theoremOne
#print axioms Erdos739.Forcing.theoremOneConsistency
#print axioms Erdos739.Forcing.relativeConsistency

/-- Regression check for the reduction using the product in Lemma 2. -/
example : Forcing.Prepare := Prep.prepare

example : Consistent ZFC → Consistent (fun t => Base t ∨ t = Preparation) :=
  Prep.preparation_consistency

example : Forcing.Build → RelativeConsistency :=
  Prep.relativeConsistency

#check Erdos739.Prep.ProductOrder.closed
#check Erdos739.Prep.preservation
#check Erdos739.Prep.Tables.lemmaTwo_i
#check Erdos739.Prep.Tables.diamond
#print Erdos739.Prep.Thinning
#check Erdos739.Prep.Tables.matching
#check Erdos739.Prep.chain_condition
#check Erdos739.Prep.omega_two
#check Erdos739.Prep.prepared
#check Erdos739.Prep.ground_thinning
#check Erdos739.Prep.preserves_cardinals
#check Erdos739.Prep.preserves_cofinalities
#check Erdos739.Prep.preserves_gch
#check Erdos739.Prep.lemmaTwo
#check Erdos739.Prep.prepared_model
#check Erdos739.Prep.preparation_consistency
#check Erdos739.Prep.prepare
#check Erdos739.Prep.theoremOneConsistency
#check Erdos739.Prep.relativeConsistency

#print axioms Erdos739.Prep.presentation
#print axioms Erdos739.Prep.State.add_index
#print axioms Erdos739.Prep.State.raiseHeight
#print axioms Erdos739.Prep.State.extend_guesses
#print axioms Erdos739.Prep.chain_union
#print axioms Erdos739.Prep.ProductOrder.closed
#print axioms Erdos739.Prep.preservation
#print axioms Erdos739.Prep.continuum
#print axioms Erdos739.Prep.generic_union
#print axioms Erdos739.Prep.tables_exist
#print axioms Erdos739.Prep.Tables.lemmaTwo_i
#print axioms Erdos739.Prep.Tables.split_at_height
#print axioms Erdos739.Prep.Aligned.amalgamate
#print axioms Erdos739.Prep.ProductOrder.compatible
#print axioms Erdos739.Prep.Aligned.merge_rows
#print axioms Erdos739.Prep.Certified.decide
#print axioms Erdos739.Prep.decide_bounded
#print axioms Erdos739.Prep.limit_decisions
#print axioms Erdos739.Prep.guess_dense
#print axioms Erdos739.Prep.Tables.guess_closed
#print axioms Erdos739.Prep.Tables.diamond
#print axioms Erdos739.Prep.decide_height
#print axioms Erdos739.Prep.one_index
#print axioms Erdos739.Prep.two_indices
#print axioms Erdos739.Prep.match_dense
#print axioms Erdos739.Prep.Tables.matching
#print axioms Erdos739.Prep.chain_condition
#print axioms Erdos739.Prep.omega_two
#print axioms Erdos739.Prep.countable_subsets
#print axioms Erdos739.Prep.same_pattern
#print axioms Erdos739.Prep.pattern_bound
#print axioms Erdos739.Prep.cover_exists
#print axioms Erdos739.Prep.closed_at
#print axioms Erdos739.Prep.thinning
#print axioms Erdos739.Prep.ground_thinning
#print axioms Erdos739.Prep.prepared
#print axioms Erdos739.Prep.small_subsets
#print axioms Erdos739.Prep.order_size
#print axioms Erdos739.Prep.order_lower
#print axioms Erdos739.Prep.support_exists
#print axioms Erdos739.Prep.nice_name
#print axioms Erdos739.Prep.nice_power_bound
#print axioms Erdos739.Prep.name_count
#print axioms Erdos739.Prep.power_bound
#print axioms Erdos739.Prep.preserves_gch
#print axioms Erdos739.Prep.small_cover
#print axioms Erdos739.Prep.preserves_cardinals
#print axioms Erdos739.Prep.preserves_cofinalities
#print axioms Erdos739.Prep.lemmaTwo
#print axioms Erdos739.Prep.prepared_model
#print axioms Erdos739.Prep.preparation_consistency
#print axioms Erdos739.Prep.gch_of_bounds
#print axioms Erdos739.Prep.prepare
#print axioms Erdos739.Prep.theoremOneConsistency
#print axioms Erdos739.Prep.relativeConsistency

/-- The induction keeps the tests of the entire fixed assignment. -/
example {M : Structure} {Z : M.Models ZFC} {ω θ L E} {p : Q.State M}
    (params : Prep.Parameters (pairs Z) ω θ L E) (h : p.Valid (pairs Z) ω θ L)
    {β} (ob : M.IsOrdinal β) (br : M.MemberSubset β p.length) :
    ∃ f, M.IsSetFunctionFromTo (pairs Z) f β ω ∧
      (∀ x y, M.PairMember (pairs Z) x y p.graph → ¬ SameValue (pairs Z) f x y) ∧
      ∀ y U, Q.Test (pairs Z) p.graph p.records y U →
        ∃ n, M.mem n ω ∧ ∀ x, M.mem x U → M.mem x β → ∀ c,
          M.PairMember (pairs Z) x c f → M.mem c n :=
  Q.segment params h ob br

#check Erdos739.Q.graph_forcing
#check Erdos739.Q.lemmaThree_i
#check Erdos739.Q.lemmaThree_ii
#check Erdos739.Q.State.Valid.omits_iff
#check Erdos739.Q.lemmaThree_iii
#check Erdos739.Direct.lift_tables

#print axioms Erdos739.Q.State.Valid.independent
#print axioms Erdos739.Q.State.Extends.tests
#print axioms Erdos739.Q.State.Valid.grow
#print axioms Erdos739.Q.State.Valid.past
#print axioms Erdos739.Q.cofinal_prefix
#print axioms Erdos739.Q.fresh_exists
#print axioms Erdos739.Q.Added.valid
#print axioms Erdos739.Q.State.Valid.add_top
#print axioms Erdos739.Q.order_exists
#print axioms Erdos739.Q.Presentation.order
#print axioms Erdos739.Q.Presentation.size
#print axioms Erdos739.Q.Presentation.graph_order
#print axioms Erdos739.Q.Presentation.high
#print axioms Erdos739.Q.Presentation.generic
#print axioms Erdos739.Q.graph_forcing
#print axioms Erdos739.Q.omits_iff_infinite
#print axioms Erdos739.Q.capture
#print axioms Erdos739.Q.State.Valid.omits_iff
#print axioms Erdos739.Q.lemmaThree_iii
#print axioms Erdos739.Q.State.Valid.odd_map
#print axioms Erdos739.Q.relabel_exists
#print axioms Erdos739.Q.Combined.proper
#print axioms Erdos739.Q.Combined.gains
#print axioms Erdos739.Q.extend_interval
#print axioms Erdos739.Q.State.Valid.guide
#print axioms Erdos739.Q.maximal_union
#print axioms Erdos739.Q.Pool.closed
#print axioms Erdos739.Q.solution_of_guide
#print axioms Erdos739.Q.segment
#print axioms Erdos739.Q.lemmaThree_i
#print axioms Erdos739.Q.lemmaThree_ii
#print axioms Erdos739.Q.extend_column
#print axioms Erdos739.Direct.extend_family
#print axioms Erdos739.Direct.Inherited.edge
#print axioms Erdos739.Direct.lift_tables

/-- The dense intersection property holds at every stage. -/
example : Direct.DenseIntersection := Direct.denseIntersection

example : Direct.NameSelection := Direct.nameSelection

/-- The full construction needs no external ladder or selection hypotheses. -/
example : Direct.LadderLimits := Direct.ladderLimits
example : Direct.CommonLadder := Direct.commonLadder
example : Direct.LadderConstruction := Direct.ladderConstruction
example : Forcing.Build := Direct.build

example : Consistent ZFC → Consistent CounterTheory := Direct.relativeConsistency

example : Consistent ZFC → Consistent TheoremOneTheory := Direct.theoremOneConsistency

example : Consistent ZFC → ¬ Derives Base Galvin := Direct.not_derives_galvin

example (con : Consistent ZFC) :
    ∃ N : Structure.{0}, N.Models CounterTheory ∧ N.SatisfiesSentence TheoremOneGraph ∧
      ∃ e : Nat → N.Domain, Function.Surjective e :=
  Direct.countermodel con

#check Erdos739.Direct.lemmaFour
#check Erdos739.Direct.Stage.decision_iff
#check Erdos739.Direct.Stage.entry_iff
#check Erdos739.Direct.Stage.bookkeeping
#check Erdos739.Direct.Tower.chain_condition
#check Erdos739.Direct.Fusion.Chain.lower
#check Erdos739.Direct.Fusion.distributive
#check Erdos739.Direct.denseIntersection
#check Erdos739.Direct.lemmaFive
#check Erdos739.Direct.Matrix.earlier
#check Erdos739.Direct.bookkeeping_slots
#check Erdos739.Direct.plan_exists
#check Erdos739.Direct.Matrix.typed
#check Erdos739.Direct.Selection.covers
#check Erdos739.Direct.nameSelection
#check Erdos739.Direct.final_order
#check Erdos739.Direct.FinalOrder.generic_graph
#check Erdos739.Direct.Classification.play_exists
#check Erdos739.Direct.Classification.classify
#check Erdos739.Direct.lemmaSix
#check Erdos739.Direct.Classified.positive
#check Erdos739.Direct.Classified.negative
#check Erdos739.Direct.Branches.realize
#check Erdos739.Direct.Classified.alternatives
#check Erdos739.Direct.ladderConstruction
#check Erdos739.Direct.Ladder.Splice.answer
#check Erdos739.Direct.Ladder.successor
#check Erdos739.Direct.Ladder.history
#check Erdos739.Direct.Ladder.branches_of_limits
#check Erdos739.Direct.Ladder.limitSteps
#check Erdos739.Direct.Ladder.Run.completion
#check Erdos739.Direct.ladderLimits
#check Erdos739.Direct.commonLadder
#check Erdos739.Direct.Stage.hitDensity
#check Erdos739.Direct.stage_chromatic
#check Erdos739.Direct.FinalOrder.gap
#check Erdos739.Direct.build
#check Erdos739.Direct.theoremOneConsistency
#check Erdos739.Direct.relativeConsistency
#check Erdos739.Direct.not_derives_galvin
#check Erdos739.Direct.theoremOne
#check Erdos739.Direct.countermodel

#print axioms Erdos739.Prep.function_bound
#print axioms Erdos739.Prep.name_count_of_hartogs
#print axioms Erdos739.Prep.cover_large
#print axioms Erdos739.Prep.SmallCover.cardinals
#print axioms Erdos739.Prep.SmallCover.cofinalities
#print axioms Erdos739.Direct.State.Valid.restrict
#print axioms Erdos739.Direct.State.Cut.unique
#print axioms Erdos739.Direct.State.Cut.compose
#print axioms Erdos739.Direct.State.Valid.lift
#print axioms Erdos739.Direct.State.Valid.include_column
#print axioms Erdos739.Direct.stage_exists
#print axioms Erdos739.Direct.Stage.order
#print axioms Erdos739.Direct.recursive_orders
#print axioms Erdos739.Direct.Tower.agree_through
#print axioms Erdos739.Direct.Tower.unique
#print axioms Erdos739.Direct.Stage.projection
#print axioms Erdos739.Direct.Stage.projected_iff
#print axioms Erdos739.Direct.Stage.equation_four
#print axioms Erdos739.Direct.State.respects_of_decisions
#print axioms Erdos739.Direct.Stage.generic_equality
#print axioms Erdos739.Direct.Stage.graph_projection
#print axioms Erdos739.Direct.Stage.graph_tables
#print axioms Erdos739.Direct.Stage.column_order
#print axioms Erdos739.Direct.Stage.length_dense
#print axioms Erdos739.Direct.Stage.agreement
#print axioms Erdos739.Direct.Stage.eq_force_iff
#print axioms Erdos739.Direct.Stage.decision_iff
#print axioms Erdos739.Direct.Stage.mem_force_iff
#print axioms Erdos739.Direct.nentry_iff_mem
#print axioms Erdos739.Direct.Stage.entry_iff
#print axioms Erdos739.Direct.common_base
#print axioms Erdos739.Direct.Stage.zero_iso
#print axioms Erdos739.Direct.Stage.restriction
#print axioms Erdos739.Direct.Stage.dense
#print axioms Erdos739.Direct.lemmaFour
#print axioms Erdos739.Direct.Stage.respects
#print axioms Erdos739.Direct.Stage.bookkeeping
#print axioms Erdos739.Direct.column_pool
#print axioms Erdos739.Direct.Stage.early_size
#print axioms Erdos739.Direct.Stage.final_size
#print axioms Erdos739.Direct.closed_representatives
#print axioms Erdos739.Direct.Stage.representative
#print axioms Erdos739.Direct.Stage.antichain_bounded
#print axioms Erdos739.Direct.Tower.chain_condition
#print axioms Erdos739.Direct.distributive_of_injection
#print axioms Erdos739.Direct.old_subset
#print axioms Erdos739.Direct.small_cover
#print axioms Erdos739.Direct.large_power_bound
#print axioms Erdos739.Direct.small_power_bound
#print axioms Erdos739.Direct.preserves_gch
#print axioms Erdos739.Direct.preservation
#print axioms Erdos739.Direct.Fusion.Chain.supremum
#print axioms Erdos739.Direct.Fusion.Chain.boundary_club
#print axioms Erdos739.Direct.Fusion.Chain.boundary_cut
#print axioms Erdos739.Direct.Fusion.Chain.mark_club
#print axioms Erdos739.Direct.Fusion.GraphUnion.extends_term
#print axioms Erdos739.Direct.Fusion.GraphUnion.valid
#print axioms Erdos739.Direct.Fusion.Column.function
#print axioms Erdos739.Direct.Fusion.Column.restriction
#print axioms Erdos739.Direct.Fusion.Column.omits
#print axioms Erdos739.Direct.Fusion.Chain.table
#print axioms Erdos739.Direct.Fusion.Chain.lower
#print axioms Erdos739.Direct.Fusion.History.chain
#print axioms Erdos739.Direct.Fusion.History.bound
#print axioms Erdos739.Direct.Fusion.History.next
#print axioms Erdos739.Direct.Fusion.history
#print axioms Erdos739.Direct.Fusion.distributive
#print axioms Erdos739.Direct.denseIntersection
#print axioms Erdos739.Direct.lemmaFive_of_distributive
#print axioms Erdos739.Direct.lemmaFive
#print axioms Erdos739.Direct.Restriction.regular_inclusion
#print axioms Erdos739.Direct.Restriction.maximal_iff
#print axioms Erdos739.Direct.matrix_bound
#print axioms Erdos739.Direct.Matrix.earlier
#print axioms Erdos739.Direct.Matrix.later
#print axioms Erdos739.Direct.bookkeeping_slots
#print axioms Erdos739.Direct.matrix_pool
#print axioms Erdos739.Direct.plan_exists
#print axioms Erdos739.Direct.Plan.locate
#print axioms Erdos739.Direct.Matrix.code
#print axioms Erdos739.Direct.meets_maximal
#print axioms Erdos739.Direct.of_generics
#print axioms Erdos739.Direct.MatrixName.function
#print axioms Erdos739.Direct.Matrix.typed
#print axioms Erdos739.Direct.default_map
#print axioms Erdos739.Direct.decision_row
#print axioms Erdos739.Direct.decision_matrix
#print axioms Erdos739.Direct.MatrixName.eq_force
#print axioms Erdos739.Direct.Plan.recurse
#print axioms Erdos739.Direct.Plan.select
#print axioms Erdos739.Direct.Selection.listed
#print axioms Erdos739.Direct.Selection.covers
#print axioms Erdos739.Direct.nameSelection
#print axioms Erdos739.Direct.final_order
#print axioms Erdos739.Direct.FinalOrder.cardinals
#print axioms Erdos739.Direct.FinalOrder.generic_graph
#print axioms Erdos739.Direct.Classification.timetable
#print axioms Erdos739.Direct.Classification.Timetable.tags
#print axioms Erdos739.Direct.Classification.accumulation_club
#print axioms Erdos739.Direct.Classification.isolated_labels
#print axioms Erdos739.Direct.Classification.Labelling.extend
#print axioms Erdos739.Direct.Classification.LabelChain.extends_slot
#print axioms Erdos739.Direct.Classification.LabelChain.unused_club
#print axioms Erdos739.Direct.Classification.LabelChain.union
#print axioms Erdos739.Direct.Classification.Evidence.restrict
#print axioms Erdos739.Direct.Classification.decide
#print axioms Erdos739.Direct.Classification.Trace.project
#print axioms Erdos739.Direct.Classification.Trace.bounds
#print axioms Erdos739.Direct.Classification.Play.labels
#print axioms Erdos739.Direct.Classification.Play.fusion
#print axioms Erdos739.Direct.Classification.Play.next
#print axioms Erdos739.Direct.Classification.play_exists
#print axioms Erdos739.Direct.Classification.Trace.bound
#print axioms Erdos739.Direct.Classification.classify
#print axioms Erdos739.Direct.Classification.Partition.cover
#print axioms Erdos739.Direct.Classification.Partition.witness
#print axioms Erdos739.Direct.Classification.ReadsColumn.occurs
#print axioms Erdos739.Direct.Classification.index_columns
#print axioms Erdos739.Direct.Classification.Indexed.witness_iff
#print axioms Erdos739.Direct.Classification.Partition.negativeBound
#print axioms Erdos739.Direct.lemmaSix
#print axioms Erdos739.Direct.result_iff
#print axioms Erdos739.Direct.PerProfile.choose
#print axioms Erdos739.Direct.Classified.alternatives
#print axioms Erdos739.Direct.entry_iff_value
#print axioms Erdos739.Direct.keep_entry
#print axioms Erdos739.Direct.change_base
#print axioms Erdos739.Direct.Listed.name
#print axioms Erdos739.Direct.AtVertex.entries
#print axioms Erdos739.Direct.Branches.realize
#print axioms Erdos739.Direct.ladderConstruction
#print axioms Erdos739.Direct.Ladder.one_exists
#print axioms Erdos739.Direct.Ladder.Above.spacing
#print axioms Erdos739.Direct.Ladder.selected
#print axioms Erdos739.Direct.Ladder.unused
#print axioms Erdos739.Direct.Ladder.prescribe
#print axioms Erdos739.Direct.Ladder.policy
#print axioms Erdos739.Direct.Ladder.update
#print axioms Erdos739.Direct.Ladder.Updated.local_iff
#print axioms Erdos739.Direct.Ladder.Splice.extends_old
#print axioms Erdos739.Direct.Ladder.Splice.inherited
#print axioms Erdos739.Direct.Ladder.Splice.valid
#print axioms Erdos739.Direct.Ladder.copy_step
#print axioms Erdos739.Direct.Ladder.idle_step
#print axioms Erdos739.Direct.Ladder.Splice.full_copy
#print axioms Erdos739.Direct.Ladder.Splice.limited
#print axioms Erdos739.Direct.Ladder.projected_answer
#print axioms Erdos739.Direct.Ladder.Splice.answer
#print axioms Erdos739.Direct.Ladder.paths
#print axioms Erdos739.Direct.Ladder.initial
#print axioms Erdos739.Direct.Ladder.Layer.batch
#print axioms Erdos739.Direct.Ladder.advance
#print axioms Erdos739.Direct.Ladder.Transition.layer
#print axioms Erdos739.Direct.Ladder.Due.agree
#print axioms Erdos739.Direct.Ladder.successor
#print axioms Erdos739.Direct.Ladder.layer_iff
#print axioms Erdos739.Direct.Ladder.round_iff
#print axioms Erdos739.Direct.Ladder.start_iff
#print axioms Erdos739.Direct.Ladder.Start.next
#print axioms Erdos739.Direct.Ladder.History.read
#print axioms Erdos739.Direct.Ladder.History.after
#print axioms Erdos739.Direct.Ladder.history
#print axioms Erdos739.Direct.Ladder.History.branches
#print axioms Erdos739.Direct.Ladder.branches_of_limits
#print axioms Erdos739.Direct.Ladder.Recorded.keep
#print axioms Erdos739.Direct.Ladder.History.index
#print axioms Erdos739.Direct.Ladder.History.mono
#print axioms Erdos739.Direct.Ladder.History.record
#print axioms Erdos739.Direct.Ladder.History.valid
#print axioms Erdos739.Direct.Ladder.History.top
#print axioms Erdos739.Direct.Ladder.History.row_at_limit
#print axioms Erdos739.Direct.Ladder.Misses.add
#print axioms Erdos739.Direct.Ladder.History.misses
#print axioms Erdos739.Direct.Ladder.History.earlier_top
#print axioms Erdos739.Direct.Ladder.History.omits
#print axioms Erdos739.Direct.Ladder.cell_iff
#print axioms Erdos739.Direct.Ladder.History.layer_at
#print axioms Erdos739.Direct.Ladder.History.extends_rows
#print axioms Erdos739.Direct.Ladder.History.cell_unique
#print axioms Erdos739.Direct.Ladder.History.cell_total
#print axioms Erdos739.Direct.Ladder.Column.unique
#print axioms Erdos739.Direct.Ladder.History.column
#print axioms Erdos739.Direct.Ladder.History.cell_of_visible
#print axioms Erdos739.Direct.Ladder.History.independent
#print axioms Erdos739.Direct.Ladder.Column.keep
#print axioms Erdos739.Direct.Ladder.Column.fn
#print axioms Erdos739.Direct.Ladder.Column.restriction
#print axioms Erdos739.Direct.Ladder.Column.omits
#print axioms Erdos739.Direct.Ladder.History.at_index
#print axioms Erdos739.Direct.Ladder.History.legal
#print axioms Erdos739.Direct.Ladder.History.support
#print axioms Erdos739.Direct.Ladder.History.supremum
#print axioms Erdos739.Direct.Ladder.History.gap
#print axioms Erdos739.Direct.Ladder.History.top_mem
#print axioms Erdos739.Direct.Ladder.History.before
#print axioms Erdos739.Direct.Ladder.History.increasing
#print axioms Erdos739.Direct.Ladder.History.spaced
#print axioms Erdos739.Direct.Ladder.History.enumerate
#print axioms Erdos739.Direct.Ladder.History.cofinal
#print axioms Erdos739.Direct.Ladder.History.accumulation
#print axioms Erdos739.Direct.Ladder.History.prefixes
#print axioms Erdos739.Direct.Ladder.History.same_rows
#print axioms Erdos739.Direct.Ladder.History.below_cut
#print axioms Erdos739.Direct.Ladder.History.at_cut
#print axioms Erdos739.Direct.Ladder.History.join
#print axioms Erdos739.Direct.Ladder.Join.split
#print axioms Erdos739.Direct.Ladder.Join.labels_fn
#print axioms Erdos739.Direct.Ladder.Join.sequence
#print axioms Erdos739.Direct.Ladder.Join.last_edge
#print axioms Erdos739.Direct.Ladder.Join.ladders
#print axioms Erdos739.Direct.Ladder.Join.valid
#print axioms Erdos739.Direct.Ladder.History.boundary
#print axioms Erdos739.Direct.Ladder.History.together
#print axioms Erdos739.Direct.Ladder.append_value
#print axioms Erdos739.Direct.Ladder.appended_eq
#print axioms Erdos739.Direct.Ladder.Boundary.append
#print axioms Erdos739.Direct.Ladder.Appended.unique
#print axioms Erdos739.Direct.Ladder.Appended.restriction
#print axioms Erdos739.Direct.Ladder.Appended.independent
#print axioms Erdos739.Direct.Ladder.Appended.omits
#print axioms Erdos739.Direct.Ladder.Boundary.short_table
#print axioms Erdos739.Direct.Ladder.ShortTable.unique
#print axioms Erdos739.Direct.Ladder.ShortTable.extends_row
#print axioms Erdos739.Direct.Ladder.ShortTable.independent
#print axioms Erdos739.Direct.Ladder.ShortTable.valid
#print axioms Erdos739.Direct.Ladder.Boundary.restart
#print axioms Erdos739.Direct.Ladder.limitSteps
#print axioms Erdos739.Direct.Ladder.History.run
#print axioms Erdos739.Direct.Ladder.run_exists
#print axioms Erdos739.Direct.Ladder.Run.labelled
#print axioms Erdos739.Direct.Ladder.Run.name
#print axioms Erdos739.Direct.Ladder.Run.order_at
#print axioms Erdos739.Direct.Ladder.Run.name_at
#print axioms Erdos739.Direct.Ladder.Run.same_stage
#print axioms Erdos739.Direct.Ladder.Run.same_value
#print axioms Erdos739.Direct.Ladder.Run.assigned_unique
#print axioms Erdos739.Direct.Ladder.Run.complete_answers
#print axioms Erdos739.Direct.Ladder.Run.follows_lower
#print axioms Erdos739.Direct.Ladder.Run.same_answers
#print axioms Erdos739.Direct.Ladder.Run.pos
#print axioms Erdos739.Direct.Ladder.Run.keep_installed
#print axioms Erdos739.Direct.Ladder.Run.known
#print axioms Erdos739.Direct.Ladder.Run.prefix_lower
#print axioms Erdos739.Direct.Ladder.Run.preserves
#print axioms Erdos739.Direct.Ladder.Run.decide_at
#print axioms Erdos739.Direct.Ladder.Run.next_answers
#print axioms Erdos739.Direct.Ladder.Run.top_lt
#print axioms Erdos739.Direct.Ladder.Run.plan
#print axioms Erdos739.Direct.Ladder.Run.row_cone
#print axioms Erdos739.Direct.Ladder.Run.ladder_edge
#print axioms Erdos739.Direct.Ladder.Run.rule
#print axioms Erdos739.Direct.Ladder.attach
#print axioms Erdos739.Direct.Ladder.Run.install
#print axioms Erdos739.Direct.Ladder.Run.advance
#print axioms Erdos739.Direct.Ladder.rank_cut
#print axioms Erdos739.Direct.Ladder.rank_full
#print axioms Erdos739.Direct.Ladder.RankCut.small
#print axioms Erdos739.Direct.Ladder.Trace.read
#print axioms Erdos739.Direct.Ladder.Run.trace_chain
#print axioms Erdos739.Direct.Ladder.Run.trace_bound
#print axioms Erdos739.Direct.Ladder.Run.next_move
#print axioms Erdos739.Direct.Ladder.Run.trace_exists
#print axioms Erdos739.Direct.Ladder.Run.full_prefix
#print axioms Erdos739.Direct.Ladder.Run.completion
#print axioms Erdos739.Direct.Ladder.limits
#print axioms Erdos739.Direct.Ladder.branches
#print axioms Erdos739.Direct.ladderLimits
#print axioms Erdos739.Direct.commonLadder
#print axioms Erdos739.Direct.Stage.alternatives
#print axioms Erdos739.Direct.Stage.hitDensity
#print axioms Erdos739.Direct.stage_chromatic
#print axioms Erdos739.Direct.FinalOrder.gap
#print axioms Erdos739.Direct.graph_extension
#print axioms Erdos739.Direct.theoremOne
#print axioms Erdos739.Direct.countermodel
#print axioms Erdos739.Direct.not_derives_galvin
#print axioms Erdos739.Direct.build
#print axioms Erdos739.Direct.theoremOneConsistency
#print axioms Erdos739.Direct.relativeConsistency
