module

public import Erdos739.Gap

@[expose] public section

/-!
# Columns and arbitrary subgraphs (Section 1, equation (1))

All maps, the extension of a partial colouring, the graph G_g and the
restriction of a column are sets of the same model. The proof works in ZF
for arbitrary palettes μ and θ provided θ has a default value.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

set_predicate SameValue / sameValue_m[𝒞] (g x y) in M using I :=
  ⟪∃ k, pairIn(x,k,g) ∧ pairIn(y,k,g)⟫

/-- Equation (1), with each edge represented in both orientations. -/
set_predicate Column / column_m[𝒞] (E g f) in M using I :=
  ⟪∀ x y, pairIn(x,y,E) → SameValue(f,x,y) → SameValue(g,x,y)⟫

set_predicate Columns / columns_m[𝒞] (V E θ μ) in M using I :=
  ⟪∀ g, functionFromTo(g,V,θ) → ∃ f, functionFromTo(f,V,μ) ∧ Column(E,g,f)⟫

/-- The second requirement on the same maps g. -/
set_predicate Hits / hits_m[𝒞] (V E θ) in M using I :=
  ⟪∀ g, functionFromTo(g,V,θ) → ∃ x y, pairIn(x,y,E) ∧ SameValue(g,x,y)⟫

end

variable {I : 𝒞.Interpretation M} {V E W D θ μ g f : M.Domain}

theorem SameValue.symm (h : SameValue I g V W) : SameValue I g W V := by
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨c, hd, hc⟩

theorem hits_iff : Hits I V E θ ↔ ¬ Colourable I V E θ := by
  constructor
  · rintro h ⟨g, hg, proper⟩
    obtain ⟨x, y, edge, k, xk, yk⟩ := h g hg
    exact proper x y k edge xk yk
  · intro h g hg
    apply Classical.byContradiction
    intro no
    exact h ⟨g, hg, fun x y k edge xk yk => no ⟨x, y, edge, k, xk, yk⟩⟩

/-- Construct an internal map on V by assigning a fixed value off W. -/
theorem extend_map (Z : M.Models ZF) (sub : M.MemberSubset W V)
    (hg : M.IsSetFunctionFromTo I g W θ) {k} (hk : M.mem k θ) :
    ∃ G, M.IsSetFunctionFromTo I G V θ ∧
      ∀ x c, M.PairMember I x c G ↔ M.PairMember I x c g ∨
        (M.mem x V ∧ ¬ M.mem x W ∧ c = k) := by
  classical
  obtainₛ G, fn, ev :=
    ⟪x ∈ V ↦ c ∈ θ | pairIn(x,c,g) ∨ (¬ x ∈ W ∧ c = k)⟫ using I
  case total =>
    intro x _
    by_cases hx : M.mem x W
    · obtain ⟨c, _, xc⟩ := hg.2.2 x hx
      exact ⟨c, Or.inl xc⟩
    · exact ⟨k, Or.inr ⟨hx, rfl⟩⟩
  case unique =>
    intro x _ c d hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact hg.1.2 x c d hc hd
    · exact (hd.1 (hg.input_mem_of_pairMember hc)).elim
    · exact (hc.1 (hg.input_mem_of_pairMember hd)).elim
    · exact hc.2.trans hd.2.symm
  case bound =>
    intro x c _ hc
    exact hc.elim (fun h => hg.output_mem_of_pairMember h) (fun h => h.2.symm ▸ hk)
  refine ⟨G, fn, fun x c => ?_⟩
  rw [ev x c]
  constructor
  · rintro ⟨hx, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  · rintro (h | ⟨hx, h⟩)
    · exact ⟨sub x (hg.input_mem_of_pairMember h), Or.inl h⟩
    · exact ⟨hx, Or.inr h⟩

/-- Extend a proper θ-colouring to a total g that separates the subgraph's edges. -/
theorem separating_map (Z : M.Models ZF) (sub : Subgraph I V E W D)
    (col : Colourable I W D θ) {k} (hk : M.mem k θ) :
    ∃ g, M.IsSetFunctionFromTo I g V θ ∧
      ∀ x y, M.PairMember I x y D → ¬ SameValue I g x y := by
  obtain ⟨h, hh, proper⟩ := col
  obtain ⟨g, hg, ev⟩ := extend_map Z sub.1 hh hk
  refine ⟨g, hg, ?_⟩
  rintro x y edge ⟨c, xc, yc⟩
  obtain ⟨hx, hy⟩ := sub.2.2.2.1 x y edge
  exact proper x y c edge
    (((ev x c).mp xc).resolve_right (fun he => he.2.1 hx))
    (((ev y c).mp yc).resolve_right (fun he => he.2.1 hy))

/-- Restrict the column to the subgraph's vertices. The subgraph need not be induced. -/
theorem Column.colourable (Z : M.Models ZF) (column : Column I E g f)
    (hf : M.IsSetFunctionFromTo I f V μ) (sub : Subgraph I V E W D)
    (separates : ∀ x y, M.PairMember I x y D → ¬ SameValue I g x y) :
    Colourable I W D μ := by
  obtain ⟨r, hr⟩ := ZF.exists_restriction Z I f W
  refine ⟨r, hr.isSetFunctionFromTo hf sub.1, ?_⟩
  intro x y c edge xc yc
  have old := ((subgraph_iff I V E W D).mp sub).2.2 x y edge
  exact separates x y edge (column x y old
    ⟨c, ((hr.2 x c).mp xc).2, ((hr.2 y c).mp yc).2⟩)

theorem Columns.lower (Z : M.Models ZF) (columns : Columns I V E θ μ)
    {k} (hk : M.mem k θ) (sub : Subgraph I V E W D) (col : Colourable I W D θ) :
    Colourable I W D μ := by
  obtain ⟨g, hg, sep⟩ := separating_map Z sub col hk
  obtain ⟨f, hf, column⟩ := columns g hg
  exact column.colourable Z hf sub sep

/-- G_g retains all vertices and exactly the edges with different g-values. -/
theorem exists_separated_subgraph (Z : M.Models ZF) (graph : Graph I V E)
    (hg : M.IsSetFunctionFromTo I g V θ) :
    ∃ D, Subgraph I V E V D ∧ Colourable I V D θ ∧
      ∀ x y, M.PairMember I x y D ↔ M.PairMember I x y E ∧ ¬ SameValue I g x y := by
  obtainₛ D, rel, ev := ⟪x, y ∈ V | pairIn(x,y,E) ∧ ¬ SameValue(g,x,y)⟫ using I
  have read (x y) :
      M.PairMember I x y D ↔ M.PairMember I x y E ∧ ¬ SameValue I g x y := by
    refine ⟨fun h => ((ev x y).mp h).2.2, fun h => ?_⟩
    obtain ⟨hx, hy⟩ := graph.2.1 x y h.1
    exact (ev x y).mpr ⟨hx, hy, h⟩
  refine ⟨D, (subgraph_iff I V E V D).mpr ⟨fun _ => id, ?_,
    fun x y h => ((read x y).mp h).1⟩, ⟨g, hg, ?_⟩, read⟩
  · refine ⟨rel.1, rel.2, fun x h => graph.2.2.1 x ((read x x).mp h).1, ?_⟩
    intro x y h
    obtain ⟨edge, ne⟩ := (read x y).mp h
    exact (read y x).mpr ⟨graph.2.2.2 x y edge, fun same => ne same.symm⟩
  · exact fun x y c edge xc yc => ((read x y).mp edge).2 ⟨c, xc, yc⟩

/-- The converse only needs the conclusion on spanning subgraphs. -/
theorem columns_of_spanning (Z : M.Models ZF) (graph : Graph I V E)
    (lower : ∀ D, Subgraph I V E V D → Colourable I V D θ → Colourable I V D μ) :
    Columns I V E θ μ := by
  intro g hg
  obtain ⟨D, sub, col, read⟩ := exists_separated_subgraph Z graph hg
  obtain ⟨f, hf, proper⟩ := lower D sub col
  refine ⟨f, hf, ?_⟩
  rintro x y edge ⟨c, xc, yc⟩
  exact Classical.byContradiction fun ne =>
    proper x y c ((read x y).mpr ⟨edge, ne⟩) xc yc

theorem columns_iff (Z : M.Models ZF) (graph : Graph I V E) {k} (hk : M.mem k θ) :
    Columns I V E θ μ ↔
      ∀ W D, Subgraph I V E W D → Colourable I W D θ → Colourable I W D μ :=
  ⟨fun h _ _ => h.lower Z hk, fun h => columns_of_spanning Z graph (h V)⟩

end Erdos739
