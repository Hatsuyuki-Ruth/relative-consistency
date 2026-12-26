module

public import Erdos739.PrepGeneric

@[expose] public section

/-!
# Turning triple tables into the functions in the preparation sentence

Extraction by Replacement retains the exact cell equations, including
empty rows. These equations also identify the first split after two
identical rows have been amalgamated at a common height.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}
variable {F T D H a b f g j d : M.Domain}

section
variable (J : 𝒞.Interpretation M)

set_predicate RowOf / rowOf_m[𝒞] (F a f X Y) in M using J :=
  ⟪functionFromTo(f,X,Y) ∧ ∀ j c, pairIn(j,c,f) ↔ Cell(F,a,j,c)⟫

end

theorem RowOf.unique (ext : Extensional M) {X Y}
    (h : RowOf I F a f X Y) (k : RowOf I F a g X Y) : f = g :=
  Structure.IsSetRelation.eq_of_pairMember_iff ext h.1.1.1 k.1.1.1
    (fun i c => (h.2 i c).trans (k.2 i c).symm)

theorem row_exists (Z : M.Models ZF) (I : 𝒞.Interpretation M) {X Y}
    (single : Single F)
    (total : ∀ j, M.mem j X → ∃ c, Cell F a j c)
    (bounds : ∀ j c, Cell F a j c → M.mem j X ∧ M.mem c Y) :
    ∃ f, RowOf I F a f X Y := by
  obtainₛ f, fn, read := ⟪j ∈ X ↦ c ∈ Y | Cell(F,a,j,c)⟫ using I
  case unique => exact fun j _ => single a j
  exact ⟨f, fn, fun j c => (read j c).trans
    ⟨And.right, fun h => ⟨(bounds j c h).1, h⟩⟩⟩

/-- An internal family of functions, with both directions of the
correspondence between a function entry and an entry of the flat table. -/
structure ProfileRows (I : 𝒞.Interpretation M) (F T L θ E : M.Domain) : Prop where
  rows : Rows I T L θ E
  read : ∀ a f, M.PairMember I a f T → RowOf I F a f θ E

structure GuessRows (I : 𝒞.Interpretation M) (D H θ : M.Domain) : Prop where
  fn : M.IsSetFunction I H
  dom : M.IsDomainOf I θ H
  read : ∀ i w, M.PairMember I i w H → RowOf I D i w i i

theorem Rectangle.asRows (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    (rect : Rectangle θ L F E) : ∃ T, ProfileRows I F T L θ E := by
  obtainₛ Y, image, T, fn, graph := ⟪a ∈ L ↦ f | RowOf(F,a,f,θ,E)⟫ using I
  case total =>
    intro a ha
    exact row_exists Z I rect.2.2.1 (rect.2.1 a ha) (fun _ _ h => (rect.bounds h).2)
  case unique => exact fun _ _ _ _ => RowOf.unique Z.1
  exact ⟨T, ⟨fn.1, fn.2.1, fun x f h => ((graph x f).mp h).2.1⟩,
    fun x f h => ((graph x f).mp h).2⟩

theorem Guesses.asRows (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    (tri : Guesses θ D) : ∃ H, GuessRows I D H θ := by
  obtainₛ Y, image, H, fn, graph := ⟪i ∈ θ ↦ w | RowOf(D,i,w,i,i)⟫ using I
  case total =>
    intro i hi
    exact row_exists Z I tri.2.2 (tri.2.1 i hi) (fun _ _ h => (tri.bounds h).2)
  case unique => exact fun _ _ _ _ => RowOf.unique Z.1
  exact ⟨H, fn.1, fn.2.1, fun i w h => ((graph i w).mp h).2⟩

theorem ProfileRows.coherent (rows : ProfileRows I F T L θ E)
    (coh : Coherent F) (af : M.PairMember I a f T) (bg : M.PairMember I b g T)
    (jt : M.mem j θ) (eq : AgreeAt I f g j) : AgreeBelow I f g j := by
  have rf := rows.read _ _ af
  have rg := rows.read _ _ bg
  obtain ⟨c, _, fc⟩ := rf.1.2.2 j jt
  have ac := (rf.2 j c).mp fc
  have bc := (rg.2 j c).mp ((eq c).mp fc)
  intro i ij k
  rw [rf.2, rg.2]
  exact ⟨coh a b j c ac bc i ij k, coh b a j c bc ac i ij k⟩

/-- Once both indices are present, their profiles differ at the height
of that condition. The old coordinates may already distinguish them. -/
theorem ProfileRows.differ (rows : ProfileRows I F T L θ E)
    (Z : M.Models ZF) (af : M.PairMember I a f T) (bg : M.PairMember I b g T)
    (ne : a ≠ b) (dt : M.mem d θ) {A} (ha : M.mem a A) (hb : M.mem b A)
    (sep : Separates d A θ F) : ¬ AgreeAt I f g d := by
  intro eq
  have rf := rows.read _ _ af
  have rg := rows.read _ _ bg
  obtain ⟨c, _, fc⟩ := rf.1.2.2 d dt
  exact ne (sep a ha b hb d dt (KP.mem_irrefl_d (ZF.modelsKP Z) d) c
    ((rf.2 d c).mp fc) ((rg.2 d c).mp ((eq c).mp fc)))

theorem first_split (Z : M.Models ZF) (o : M.IsOrdinal θ) (dt : M.mem d θ)
    (diff : ¬ AgreeAt I f g d) : ∃ j, M.mem j θ ∧ FirstSplit I f g j := by
  obtainₛ S, spec := ⟪j ∈ θ | ¬ AgreeAt(f,g,j)⟫ using I
  obtain ⟨j, hj, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    (show ∃ x, M.mem x S from ⟨d, (spec d).mpr ⟨dt, diff⟩⟩)
  obtain ⟨jt, neq⟩ := (spec j).mp hj
  refine ⟨j, jt, ?_, neq⟩
  intro i ij
  exact Classical.byContradiction fun h =>
    least i ((spec i).mpr ⟨o.transitive j jt i ij, h⟩) ij

end Erdos739.Prep
