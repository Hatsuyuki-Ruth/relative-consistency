module

public import YesMetaZFC.SetTheory.GeneralizedContinuum
public import YesMetaZFC.SetTheory.Kuratowski
public import YesMetaZFC.SetTheory.Definitional.Project.Derivation

@[expose] public section

/-!
# The relative consistency question for Erdős 739 under GCH

`Galvin` is a closed first-order sentence of YesMetaZFC's membership language.
`RelativeConsistency` is the target proposition in Lean. All object-level
quantifiers range over sets in a single model, including those over colourings.

Each `set_predicate` declaration produces the displayed predicate on models,
a formula and a proof that the formula expresses the predicate.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u

set_predicate_rule relationSet := Formula.satisfies_isRelation_iff
set_predicate_rule pairIn := Formula.satisfies_orderedPairMem_iff
set_predicate_rule functionFromTo := Formula.satisfies_isFunctionFromTo_iff
set_predicate_rule embedsInto := Formula.satisfies_cardinalLessOrEqual_iff
set_predicate_rule isOmega := Formula.satisfies_isOmega_iff
set_predicate_rule infiniteCardinal := Formula.satisfies_isInfiniteCardinal_iff

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- A symmetric loop-free relation on V. The vertex set may include isolated vertices. -/
set_predicate Graph / graph_m[𝒞] (V E) in M using I :=
  ⟪relationSet(E) ∧
    (∀ x y, pairIn(x,y,E) → x ∈ V ∧ y ∈ V) ∧
    (∀ x, ¬ pairIn(x,x,E)) ∧
    (∀ x y, pairIn(x,y,E) → pairIn(y,x,E))⟫

/-- A subgraph may discard both vertices and edges between retained vertices. -/
set_predicate Subgraph / subgraph_m[𝒞] (V E W D) in M using I :=
  ⟪W ⊆ V ∧ D ⊆ E ∧ Graph(W,D)⟫

/-- An internal total function assigns different colours to adjacent vertices. -/
set_predicate Colourable / colourable_m[𝒞] (V E C) in M using I :=
  ⟪∃ f, functionFromTo(f,V,C) ∧
    ∀ x y c, pairIn(x,y,E) → pairIn(x,c,f) → ¬ pairIn(y,c,f)⟫

/-- For a cardinal κ, χ(V,E) = κ iff the graph is κ-colourable and κ embeds into every sufficient palette. -/
set_predicate ChromaticEq / chromaticEq_m[𝒞] (V E κ) in M using I :=
  ⟪Colourable(V,E,κ) ∧ ∀ C, Colourable(V,E,C) → embedsInto(κ,C)⟫

/-- The condition κ < χ(G) says that no proper κ-colouring exists. -/
set_predicate GalvinIn / galvin_m[𝒞] () bound in M using I :=
  ⟪∀ V E ω κ, Graph(V,E) → isOmega(ω) → infiniteCardinal(ω,κ) →
    ¬ Colourable(V,E,κ) → ∃ W D, Subgraph(V,E,W,D) ∧ ChromaticEq(W,D,κ)⟫

end

noncomputable section

/-- Galvin's universal graph assertion, with Kuratowski coding for ordered pairs. -/
def Galvin : Sentence := ⟨galvin_m kpair_convention_l, galvin_m_freeClosed kpair_convention_l⟩

def NotGalvin : Sentence := ⟨.neg Galvin.formula, Galvin.freeClosed⟩

abbrev Base : SetTheory.Theory := ZFC_GCH kpair_convention_l

def CounterTheory : SetTheory.Theory := fun s => Base s ∨ s = NotGalvin

/-- Con(ZFC) → Con(ZFC + GCH + ¬Galvin). Consistency means no derivation of falsity. -/
def RelativeConsistency : Prop :=
  Consistent ZFC → Consistent CounterTheory

end
end Erdos739
