# Erdős 739 under GCH in YesMetaZFC

The [statement](Erdos739/Statement.lean) defines a closed sentence `Galvin` in the pure membership language. The target has no parameters.

```lean
def RelativeConsistency : Prop :=
  Consistent ZFC → Consistent CounterTheory
```

`CounterTheory` extends ZFC with GCH and the negation of `Galvin`. Here `Consistent` means that the first-order proof system has no derivation of falsity.

**Lean proves Theorem 1, Corollary 7 and the relative consistency implication.** The declarations in [DirectConstruction](Erdos739/DirectConstruction.lean) belong to the `Erdos739.Direct` namespace.

```lean
theorem ladderLimits : LadderLimits
theorem commonLadder : CommonLadder
theorem ladderConstruction : LadderConstruction
theorem build : Forcing.Build
theorem theoremOneConsistency : TheoremOneConsistency
theorem relativeConsistency : RelativeConsistency
theorem not_derives_galvin (con : Consistent ZFC) : ¬ Derives Erdos739.Base Galvin
```

[TheoremOne](Erdos739/TheoremOne.lean) gives the forcing statement and a countermodel. Starting with an externally countable model of ZFC + GCH, `Direct.theoremOne` gives a preparation order and, in each extension by that order, a graph order. The composite check map preserves all ground cardinals and cofinalities. GCH holds after both stages. `Direct.countermodel` uses Con(ZFC) to obtain the initial model and realize both generics. It requires no assumption of transitivity or external well-foundedness.

[GenericGap](Erdos739/GenericGap.lean) proves `Direct.FinalOrder.gap` for the symmetrization of the generic edge union. It is a triangle-free graph on ω₂ with chromatic number ℵ₂. At each vertex the earlier neighbours, if any, form a cofinal sequence of order type ω₁. Each subgraph is countably colourable or has chromatic number ℵ₂. Retaining only a bounded part of each earlier neighbourhood guarantees countable colourability.

[TheoremOneGraph](Erdos739/GraphConclusion.lean) expresses the graph conclusion as a closed sentence. The conclusion of `TheoremOneConsistency` asserts the consistency of ZFC with GCH and this graph sentence. Theorems 8 and 9 of the draft lie outside the present formalization.

## Proofs from the draft

The formalization covers Theorem 1 and Corollary 7 of *Chromatic gaps at double successors under GCH*. The vertex ordinal is λ in the paper and `L` in Lean. In the forcing modules `T` and `S` code the directed edge and label tables of the conditions. `Occurs T p x y` reads a pair from the table at condition p.

| Part | What Lean proves |
| --- | --- |
| §1, equation (1) | [Columns](Erdos739/Columns.lean) extends a partial colouring, restricts a column and constructs the graph of edges whose endpoints have different values under a given map. [DoubleSuccessor](Erdos739/DoubleSuccessor.lean) shows that the two conditions on maps together are equivalent to χ = μ⁺⁺ and omission of θ = μ⁺. |
| §2, Lemma 2 | [Profiles](Erdos739/Profiles.lean) defines the closed preparation sentence. [PrepStage](Erdos739/PrepStage.lean) proves the product has size λ, is countably closed and λ-cc, and gives profiles satisfying both clauses and functional diamond while preserving cardinals, cofinalities and GCH. |
| §3, graph order | [QData](Erdos739/QData.lean) defines the conditions, including marks and unused records. [QStage](Erdos739/QStage.lean) proves the size, density and generic ladder conclusions for Q. |
| §3, Lemma 3 | [LemmaThree](Erdos739/LemmaThree.lean) constructs proper countable colourings with finite image on each test and proves the extension lemma with a prescribed value. [QOmission](Erdos739/QOmission.lean) proves the record criterion and persistence. |
| §4, Lemma 4 | [LemmaFour](Erdos739/LemmaFour.lean) proves the complete projection and density statements for the recursive orders, including limits. [DirectAtomic](Erdos739/DirectAtomic.lean) and [DirectEntry](Erdos739/DirectEntry.lean) show that restricting a condition preserves its decisions about earlier names. |
| §4, Lemma 5 | [DirectSize](Erdos739/DirectSize.lean) and [DirectChainCondition](Erdos739/DirectChainCondition.lean) give the size bounds and Λ-cc. [FusionRecursion](Erdos739/FusionRecursion.lean) meets θ dense open sets. [LemmaFive](Erdos739/LemmaFive.lean) deduces <λ-distributivity and preservation of GCH, cardinals and cofinalities at each stage. |
| §4, bookkeeping | [DirectPlan](Erdos739/DirectPlan.lean) schedules the antichain tables uniformly. [NameSelection](Erdos739/NameSelection.lean) proves that every final map has a selected earlier name forced equal to it on the specified cone. [DirectCoverage](Erdos739/DirectCoverage.lean) and [FinalOrder](Erdos739/FinalOrder.lean) give the columns. |
| §5, Lemma 6 | [LemmaSix](Erdos739/LemmaSix.lean) proves the request classification in decision form, with a common bound for negative requests and arbitrarily high witnesses for positive ones. |
| §6 | [LadderSuccessor](Erdos739/LadderSuccessor.lean) implements the simultaneous steps. [LadderShortLimit](Erdos739/LadderShortLimit.lean) constructs the histories at shorter limits. [RealizationData](Erdos739/RealizationData.lean) constructs the final ladder, label and support. |
| §7 | [RealizationFinal](Erdos739/RealizationFinal.lean) completes the columns at one vertex for all profiles. [Matching](Erdos739/Matching.lean) and [DirectConstruction](Erdos739/DirectConstruction.lean) give the monochromatic edge argument. [GenericGap](Erdos739/GenericGap.lean) proves the whole graph has chromatic number ℵ₂ at every stage with the required earlier names. |
| Corollary 7 | [Greedy](Erdos739/Greedy.lean) uses recursion in ZF to assign each vertex the least available colour. [Bounded](Erdos739/Bounded.lean) embeds a bounded ladder segment into an ordinal below θ, then proves countable colourability from the graph hypotheses of Theorem 1. Bounds can vary by vertex. |

## The preparation product in Lemma 2

All sets, sequences, names and functions below are internal to the relevant YesMetaZFC model. In the ground model, θ denotes ω₁ and L denotes ω₂.

| Step | Lean result |
| --- | --- |
| Conditions | [PrepData](Erdos739/PrepData.lean) encodes the rectangular table of profiles and the triangular table of guesses. [PrepOrder](Erdos739/PrepOrder.lean) constructs the carrier and order as ground sets. [PrepParameters](Erdos739/PrepParameters.lean) supplies the even colours and a positive weakest condition. The two lengths vary independently. |
| Closure | [PrepRows](Erdos739/PrepRows.lean) and [PrepExtend](Erdos739/PrepExtend.lean) extend supports, heights and guesses. [PrepUnion](Erdos739/PrepUnion.lean) verifies directed unions. [PrepClosed](Erdos739/PrepClosed.lean) uses Replacement on all five fields of a model-internal descending ω-sequence and proves `ProductOrder.closed`. |
| Preservation | [PrepPreservation](Erdos739/PrepPreservation.lean) shows that the forcing preserves ω₁ and adds no reals, ω-sequences from old sets or countable subsets of old sets. [PrepCardinals](Erdos739/PrepCardinals.lean) proves CH in the extension from ground GCH. |
| Lemma 2(i) | [PrepDense](Erdos739/PrepDense.lean) covers every index and coordinate. [PrepLift](Erdos739/PrepLift.lean) and [PrepGeneric](Erdos739/PrepGeneric.lean) take the unions in the quotient model. [PrepRead](Erdos739/PrepRead.lean) and [PrepProfiles](Erdos739/PrepProfiles.lean) extract the two functions. Distinct profiles split and never agree again. This holds on the image of L before establishing that it remains a cardinal. |
| Functional diamond | [PrepDecide](Erdos739/PrepDecide.lean) and [PrepBound](Erdos739/PrepBound.lean) decide a countable restriction and bound its range. [PrepRounds](Erdos739/PrepRounds.lean) and [PrepGuess](Erdos739/PrepGuess.lean) use internal dependent choice and append the decided restriction at the union length. [PrepDiamond](Erdos739/PrepDiamond.lean) names the target function and the map taking each ordinal to the next point of the club. Closure under the latter puts the union length in the club. The quantifiers include new functions and new clubs. |
| Lemma 2(ii) | [PrepRowDecide](Erdos739/PrepRowDecide.lean) and [PrepTags](Erdos739/PrepTags.lean) decide the colour and answer prefix at each distinguished index. Using the pair supplied by `ground_thinning`, [PrepAmalgamate](Erdos739/PrepAmalgamate.lean) and [PrepMatching](Erdos739/PrepMatching.lean) give a common condition at height d. The two profiles agree below d and split at d. |
| Thinning | [PrepSmall](Erdos739/PrepSmall.lean), [PrepPattern](Erdos739/PrepPattern.lean), [PrepSizes](Erdos739/PrepSizes.lean) and [PrepPatternBound](Erdos739/PrepPatternBound.lean) bound the number of possible patterns at any β < λ by θ. [PrepCover](Erdos739/PrepCover.lean) and [PrepThinning](Erdos739/PrepThinning.lean) find two aligned conditions. |
| Chain condition | [PrepChainCondition](Erdos739/PrepChainCondition.lean) uses the same `Thinning` with constant tags to show every internal antichain has size at most θ. [PrepCardinals](Erdos739/PrepCardinals.lean) then reflects a purported injection of L into θ to a ground injection into θ × θ, preserving ω₂. |
| Size and GCH | [PrepSize](Erdos739/PrepSize.lean) proves size λ. [PrepNice](Erdos739/PrepNice.lean) and [PrepEvaluation](Erdos739/PrepEvaluation.lean) use small predense families of conditions to code every new subset of an old set. [PrepPower](Erdos739/PrepPower.lean) bounds the codes in the ground model and transfers the upper bound to every uncountable cardinal of the extension. |
| All cardinals and cofinalities | [PrepCovering](Erdos739/PrepCovering.lean) proves that a subset of an old set with size below an old uncountable cardinal κ is covered by an old subset of size below κ. This excludes both cardinal collapses and new shorter cofinal sequences. YesMetaZFC defines cofinality for limit ordinals using increasing sequences. |

### Two choices in the proof

The paper uses a full Δ-system, but each application in Lean requires only a pair of conditions. For every β < λ, bound the indices and supports of representatives of every pattern at β. Choose a closure point δ of this bound function with cofinality θ. Some β < δ bounds the part of the δ-th support below δ. A representative of this β-pattern with its whole support below δ agrees on the overlap. It also has the same set of profile rows, distinguished row, colour and answer prefix.

For diamond, associate to a club C in the extension the function sending j to the least point of C strictly above j. The ω rounds decide this function together with the target function. The union length is nonzero and closed under the club function, hence belongs to C. Appending the decided target restriction gives the requested guess.

## The graph coordinate and Lemma 3

The graph condition stores its successor length ρ, the directed edge relation, the labels and the record relation. The model codes each relation as a set of ordered pairs. A missing row at a point of cofinality θ is a mark. [QData](Erdos739/QData.lean) checks spacing, exact prefixes at proper accumulation points, and clubs disjoint from the records at marks. End extension fixes the entire old segment, including blanks.

| Step | Lean result |
| --- | --- |
| Extension | [QLength](Erdos739/QLength.lean) extends by marks and blanks to every larger successor length below λ. [QFresh](Erdos739/QFresh.lean) takes the first point of cofinality θ above a fresh label b and an increasing cofinal sequence of successors above b. This uses the endpoint and spacing properties of the paper's construction without computing b + θ. [QPrefix](Erdos739/QPrefix.lean), [QInstall](Erdos739/QInstall.lean) and [QTop](Erdos739/QTop.lean) install the ladder and check every required record. |
| Size and generic graph | [QOrder](Erdos739/QOrder.lean) constructs the internal carrier and order. [QSize](Erdos739/QSize.lean) proves that all of Q has size λ under GCH. [QGraph](Erdos739/QGraph.lean) provides the two reading tables for any order projecting to Q. [QStage](Erdos739/QStage.lean) proves triangle-freeness, the ladder shape and the existence of a whole ladder above every bound in the generic extension. The vertex ordinal and ladder lengths here are check images of ground ordinals. |
| Lemma 3(iii) | [QColours](Erdos739/QColours.lean) identifies infinitely many missed odd colours with unbounded omission in the model's ω. [QOmission](Erdos739/QOmission.lean) considers the least cut at which omission could fail. This must be a limit where the test is cofinal. A proper prefix is recorded, and a whole ladder has all its colours witnessed in a bounded part by regularity. When the domain is a successor ordinal, the record criterion survives end extension. |
| Common extension step | [QExceptional](Erdos739/QExceptional.lean) chooses odd colours by internal recursion. Each test contains at most one new vertex with an old neighbour. [QRecolour](Erdos739/QRecolour.lean) uses an increasing enumeration of even colours above the reserved value. [QInterval](Erdos739/QInterval.lean) checks all new edges and bounds the new image of each test. [QExtension](Erdos739/QExtension.lean) proves that the step preserves omission and, when present, finite images. |
| Lemma 3(i) | [QBoundary](Erdos739/QBoundary.lean) chooses the paper's interval boundaries. If a test ends at the target ordinal, the rightmost vertices of all intervals receive the same colour. Otherwise no test is cofinal at an intermediate limit. [QChain](Erdos739/QChain.lean), [QPartial](Erdos739/QPartial.lean) and [QLimit](Erdos739/QLimit.lean) use an internal maximal chain of partial colourings at these cuts. Its union satisfies the same bounds and must reach the target, since any shorter cut admits another interval. [LemmaThree](Erdos739/LemmaThree.lean) closes the ordinal induction, using a constant auxiliary map on singleton intervals. |
| Lemma 3(ii) | `Q.lemmaThree_ii` uses part (i) on the new interval. It preserves old entries, separates every edge with a new endpoint and can prescribe a colour at one new vertex without old neighbours. The old colouring may be improper on old edges. `Q.extend_column` combines all three parts when the graph grows. |
| Lemma 4, tables | [DirectColumns](Erdos739/DirectColumns.lean) chooses all extended and newly started columns by uniformization inside the model. [DirectSplice](Erdos739/DirectSplice.lean) retains the supplied family below the cut and extends the old columns at and above it. The support still has size at most θ. In each extended column, every monochromatic edge was already monochromatic in the old column. |

## The direct orders in §4

Here Λ is the Hartogs number of λ. A stage is encoded by its carrier and order relation. The tower H lists these pairs through stage Λ. The separate table N supplies the names. All three tables of a graph condition and the supported columns belong to the ground model.

| Step | Lean result |
| --- | --- |
| Defining the orders | [DirectData](Erdos739/DirectData.lean) and [DirectOrder](Erdos739/DirectOrder.lean) define the condition codes and construct an individual order. [DirectRecursion](Erdos739/DirectRecursion.lean) uses internal transfinite recursion to construct H. [DirectPrefix](Erdos739/DirectPrefix.lean) proves uniqueness and shows that identical choices of names below α determine identical orders through α. |
| Equation (4) | When a column gives both ends of an edge the same colour, conditions deciding a common map value must be dense below the earlier restriction. [DirectDecision](Erdos739/DirectDecision.lean) identifies the cone in the definition with that of the restricted condition and proves agreement in every generic containing it. The common value may be decided later. |
| Lifting | [DirectRestriction](Erdos739/DirectRestriction.lean) proves the cut laws. [DirectLift](Erdos739/DirectLift.lean) checks (4) for the splice. On each side, every edge requiring agreement comes from the corresponding old condition, and every strengthening of the new prefix extends that old prefix. This proves all the requirements simultaneously. |
| Projections and density | [DirectProjection](Erdos739/DirectProjection.lean) proves exact lifting and shows that the projected generic is the intersection with the naturally included smaller order. [DirectBase](Erdos739/DirectBase.lean) supplies a common weakest positive condition for all stages and the isomorphism between the positive part of P₀ and Q. [DirectGraph](Erdos739/DirectGraph.lean) and [DirectRead](Erdos739/DirectRead.lean) give the graph, label and column tables with the required density and persistence. |
| Name decisions | Internal induction on entries of earlier names gives equivalence of forced equalities and memberships at a condition and its restriction. Testing an entry at ground arguments reduces to membership of the checked ordered pair. Neither conclusion requires external countability or external well-foundedness. |
| Size and chain condition | Under GCH, each stage below Λ has size at most λ and the last has size at most Λ. [DirectBound](Erdos739/DirectBound.lean) picks a closure point δ of cofinality λ for the bounds on representatives of restrictions. Any condition has at most θ indices, so its cut at δ already equals its cut at some β below δ. A representative supported below δ is compatible by exact lifting. In an antichain that representative must be the condition itself. Thus the entire antichain lies in one earlier stage. |
| Common strengthening | [FusionChain](Erdos739/FusionChain.lean) reserves the supremum of all previous lengths before each new strengthening. [FusionCollect](Erdos739/FusionCollect.lean) takes internal unions and bounds their sizes. [FusionClub](Erdos739/FusionClub.lean) shows that at a limit supremum the previous lengths together with their limit points give a club of reserved positions. For each such position, consider the first length that passes it. The union of the preceding lengths is exactly that position. |
| Last vertex | [FusionGraph](Erdos739/FusionGraph.lean) verifies the mark using this club when the supremum has cofinality θ. [FusionColumn](Erdos739/FusionColumn.lean) puts zero in every column at the last vertex. End extension keeps each record and its colours fixed once both the row and column are present. [FusionLower](Erdos739/FusionLower.lean) checks (4) in a term containing both the column and the upper endpoint of the edge. |
| Distributivity and preservation | [FusionRecursion](Erdos739/FusionRecursion.lean) uses transfinite dependent choice in the model to meet θ dense open sets. [DirectPreservation](Erdos739/DirectPreservation.lean) reindexes smaller families by injections and shows that small subsets come from the ground. [DirectGCH](Erdos739/DirectGCH.lean) bounds the larger power sets using the chain condition and counts of names. |
| Uniform schedule | [DirectMatrices](Erdos739/DirectMatrices.lean) counts tables of λ maximal antichains with θ-valued answers. An empty name table gives a carrier containing all possible final carriers. This gives one pool of size at most Λ for all choices of names. [DirectSlots](Erdos739/DirectSlots.lean) schedules every table cofinally often. [DirectPlan](Erdos739/DirectPlan.lean) finds a slot where all rows of a final table are already maximal. |
| Names and decisions | [MatrixName](Erdos739/MatrixName.lean) pairs checked graph entries with conditions. [MatrixValue](Erdos739/MatrixValue.lean) proves that the top forces the resulting name to be a map. [MatrixDecisions](Erdos739/MatrixDecisions.lean) takes maximal antichains deciding the given map below the specified condition, using zero at incompatible conditions. The two names are forced equal on that cone even with different check bases. |
| Name recursion | [NameRecursion](Erdos739/NameRecursion.lean) computes the order at ξ from the preceding names, using the scheduled name whenever it is typed and allowing a constant map otherwise. [NameSelection](Erdos739/NameSelection.lean) uses prefix independence to transfer these choices to the completed tower. The sequence belongs to the ground model. External countability of the prepared model permits testing forcing statements with generics. |

## From ground conditions to the graph extension

1. [GenericUnion](Erdos739/GenericUnion.lean) constructs the table union by Separation using the internal generic set. [GenericGraph](Erdos739/GenericGraph.lean) proves that end extension fixes each nonempty row and its labels. The old cofinal enumeration remains valid in the quotient model.
2. [GenericColumn](Erdos739/GenericColumn.lean) obtains a total function from dense partial tables. Directedness brings the two entries, an edge and an accepted condition together.
3. [Density](Erdos739/Density.lean) uses the truth lemma to find a name for each map in the extension. [FinalOrder](Erdos739/FinalOrder.lean) supplies the order and the bookkeeping, then proves the subgraph dichotomy for the graph obtained by symmetrizing the generic union.
4. [Transfer](Erdos739/Transfer.lean) identifies the two Hartogs numbers in the extension. [GenericGap](Erdos739/GenericGap.lean) combines the density argument below with the subgraph dichotomy. [TheoremOne](Erdos739/TheoremOne.lean) uses the first generic quotient as the ground model for the second forcing and composes the two preservation results.

## Why the whole graph needs ℵ₂ colours

For each proposed θ-colouring h, we force a monochromatic edge. At a new vertex y the column colour may depend on a profile, and the map attached to that column may depend on earlier columns. Guessing all the map values in advance would leave their correctness unproved.

1. **Classify the requests.** [LabelUnion](Erdos739/LabelUnion.lean) keeps a club of unused labels at limit stages. [ClassificationPartition](Erdos739/ClassificationPartition.lean) and [ClassificationRoot](Erdos739/ClassificationRoot.lean) produce one bound γ and a root condition containing every permanently labelled column. Above γ only positive requests can be witnessed.
2. **Build one ladder.** [LadderLayer](Erdos739/LadderLayer.lean) indexes each row by a full profile and an answer function. At round i the row at stage ξ depends only on the visible profile and the answers with labels below i at stages through ξ. [LadderAnswer](Erdos739/LadderAnswer.lean) proves that if a copied colour at the chosen top agrees with the profile colour, the earlier restriction already forces the corresponding map answer there.
3. **Take limits.** [LadderUnionOmission](Erdos739/LadderUnionOmission.lean) handles columns that first appear partway through the construction. An earlier record controls a limit prefix. After finitely many further terms, every colour is even or 1. [LadderBoundary](Erdos739/LadderBoundary.lean) joins the graphs. Shorter limits receive records. At the final cut δ (called y in the paper), the ladder consists of all the chosen tops and has label γ.
4. **Decide before attaching.** [RealizationDecision](Erdos739/RealizationDecision.lean) decides the value of each labelled map at δ inside its earlier order. [RealizationPrefix](Erdos739/RealizationPrefix.lean) proves that all completions consistent with those decisions give the same earlier tables. [RealizationColour](Erdos739/RealizationColour.lean) takes the profile colour at labelled columns and the least missing odd colour elsewhere. [RealizationRule](Erdos739/RealizationRule.lean) verifies equation (4) at old edges and at edges into δ.
5. **Process the entire support.** [RealizationStep](Erdos739/RealizationStep.lean) extends the new column properly if the decision lengthened the graph. [RealizationTrace](Erdos739/RealizationTrace.lean) uses the order type of the support, which can exceed θ while still having cardinality at most θ. [RealizationBound](Erdos739/RealizationBound.lean) applies Lemma 5 at each cut. [RealizationRecursion](Erdos739/RealizationRecursion.lean) performs transfinite dependent choice in the ground model.
6. **Match two profiles.** [RealizationFinal](Erdos739/RealizationFinal.lean) gives a completed branch for each profile. [BranchDecision](Erdos739/BranchDecision.lean) decides h(δ). [JointChoices](Erdos739/JointChoices.lean) collects those choices in the model. Lemma 2 supplies a pair with the same colour and matching answer prefixes. The right branch certifies positivity. The left branch extends the selected condition and forces h(tᵢ) = h(δ) on an edge. Compatibility between the two branches is unnecessary.

## Reading the statement

A graph is a vertex set and a symmetric, irreflexive relation of Kuratowski pairs. A subgraph may discard vertices or edges. A proper colouring is a set in the model coding a total function. An infinite cardinal κ is an initial ordinal with an injection from the model's ω. All these quantifiers are internal, including those over possible subgraphs and colourings in the final extension.

| File | Main checked result |
| --- | --- |
| [Chromatic.lean](Erdos739/Chromatic.lean) | Every graph has a chromatic number in the model. It equals κ exactly when the graph is κ-colourable and κ embeds into every palette admitting a proper colouring. It exceeds κ exactly when no proper κ-colouring exists. |
| [Interpretation.lean](Erdos739/Interpretation.lean) | `satisfies_galvin_iff` recovers the usual statement using χ. `counterTheory_iff` identifies a model of the target theory with a ZFC model satisfying GCH and containing a counterexample. |
| [Consistency.lean](Erdos739/Consistency.lean) | The target is equivalent both to obtaining an externally countable countermodel from Con(ZFC) and to Con(ZFC) → ZFC + GCH ⊬ Galvin. |
| [Gap.lean](Erdos739/Gap.lean) | The closed sentence `AlephOneGap` gives the part of Theorem 1 needed here. Its graph fails to admit an ℵ₁-colouring and every ℵ₁-colourable subgraph is countably colourable. This rules out a subgraph of chromatic number ℵ₁. |
| [Forcing.lean](Erdos739/Forcing.lean) | Constructibility gives Con(ZFC) → Con(ZFC + GCH). The two choices of starting theory are equivalent for this target. Generic extensions allow a conditional reduction to two stages. |

Graphs, cardinals and colourings are interpreted in the constructed model. The consistency implication makes no assumption about GCH in Lean’s ambient universe.

## Standalone Challenge and Comparator

[Challenge.lean](Challenge.lean) presents the relative consistency result using model existence. It uses only Lean core. A `World` can have any nonempty domain in `Type`, with an arbitrary membership relation. Its sets, functions, subgraphs and colourings all live inside that structure.

```lean
theorem relativeConsistency :
    (∃ M : World, M.IsZFC) → ∃ M : World, M.IsZFC ∧ M.GCH ∧ ¬ M.Galvin
```

[Solution.lean](Solution.lean) proves that this statement is equivalent to [the syntactic implication](Erdos739/Statement.lean#L74), then applies [`Erdos739.Direct.relativeConsistency`](Erdos739/DirectConstruction.lean#L125). The key steps are in the namespace `Erdos739.Palomar`.

- `Bridge.zfc_iff` matches the axioms, including separation and collection for all finite formulas with parameters.
- `Bridge.counter_iff` identifies a single model satisfying ZFC, GCH and the failure of Galvin’s assertion with a model of `CounterTheory`.
- `relativeConsistency_iff` uses soundness and completeness on each side. The hypothesis requires only a model of ZFC.

Run the following commands here with Python 3 and the pinned Lean toolchain. Lake Comparator uses Git and Bubblewrap (`bwrap`) on Linux with namespace support.

```sh
python3 sync_challenge.py --check
lake --wfail build Solution
lake build Challenge
lake comparator
```

[comparator.json](comparator.json) selects `Erdos739.Palomar.relativeConsistency` and permits `propext`, `Classical.choice` and `Quot.sound`. The single `sorry` in the Challenge stands in for the proof and triggers an expected build warning. The Solution imports [PalomarStatement.lean](PalomarStatement.lean) and the original proof. It never imports the Challenge.

To change the statement, edit the definitions in `PalomarStatement.lean` or the final theorem in `Solution.lean`, then run [`python3 sync_challenge.py`](sync_challenge.py) and repeat the checks. The default Lake target and [saved export](../verification/README.md) cover the original proof. Run Comparator separately to check the standalone statement against the Solution.

## Building with the module system

The project pins Lean 4.36.0 and uses a [local port of YesMetaZFC](vendor/YesMetaZFC/README.md) based on the upstream revision `fdf328e5`. All 684 imported library modules are in the repository. With the toolchain installed, the proof builds offline. A normal macOS or Linux checkout can use Lake directly.

```sh
lake build
./check.sh --replay
```

### Optional Linux build on an ARM64 Mac

[`linux.sh`](linux.sh) runs commands in an offline, non-root Docker container. It mounts the project read-only and keeps Linux build products under `.lake/linux/project` and `.lake/linux/yes`. Subsequent runs use those same caches. Native Lake builds use separate directories. The container exits after each command.

The runner requires a local ARM64 `ubuntu:24.04` image. Place the unpacked Linux ARM64 Lean release at `.lake/linux/lean` or set `LEAN_LINUX_ROOT` to its absolute path. The runner checks the version against `lean-toolchain`.

```sh
./linux.sh lake build Solution
./linux.sh ./check.sh --replay
```

For the sandboxed Comparator check, use `lake comparator --paranoid` in a Linux environment with Git, Bubblewrap and permission to create user and mount namespaces. Docker's default container settings can prevent a nested sandbox from starting. The ordinary build and replay commands work without Bubblewrap.

## Verification

The [saved export](../verification/README.md) can be checked without a Lake build or a local copy of YesMetaZFC. It contains the proof terms and their dependencies.

Run `./check.sh` in this directory. The script builds the proof and Solution with warnings treated as errors, then runs [Check.lean](Check.lean). This file unfolds the target by definitional equality, checks that the conclusions require no extra construction hypotheses and prints the axiom dependencies.

Run `./check.sh --replay` to add [proof export and replay](replay.sh). This exports the main theorems and their transitive dependencies, including declarations from YesMetaZFC. Lean’s kernel replays them in an empty environment. Nanoda checks the same export independently, accepting only `propext`, `Classical.choice` and `Quot.sound` as axioms. The export is temporary.

The [clean build log](../verification/checked.txt) includes the original 414 axiom reports. The [sandboxed Comparator log](../verification/comparator.log) covers the separate standalone Challenge and Solution.

On a fresh checkout with elan installed, Lake uses the [toolchain](lean-toolchain) and [manifest](lake-manifest.json) in this directory. The `--replay` option also requires `leanexport`, `leanchecker` with `--from-export` and `nanoda_bin` on the Lake environment’s path. The saved proof can be checked directly with [these instructions](../verification/README.md).
