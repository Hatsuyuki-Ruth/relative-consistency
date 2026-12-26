module

public import Erdos739.DoubleSuccessor
public import YesMetaZFC.SetTheory.Card.Cofinality.Basic

@[expose] public section

/-!
# From the directed ladders to a triangle-free graph (Section 3)

A contains (x,y) for x ∈ L_y. P contains the labels of the tops.
Spacing applies to every test U, including records which are never used
as ladders. We separate the rule on a single test from the global data.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

set_predicate_rule cofinalSequence := Formula.satisfies_isCofinalOrdinalSequence_iff
set_predicate_rule isRange := Formula.satisfies_isRange_iff

section
variable (I : 𝒞.Interpretation M)

set_predicate TriangleFree / triangleFree_m[𝒞] (E) in M using I :=
  ⟪∀ x y z, pairIn(x,y,E) → pairIn(y,z,E) → ¬ pairIn(z,x,E)⟫

/-- Every nonempty earlier neighbourhood is the range of a strictly increasing
sequence of length θ cofinal in its vertex. -/
set_predicate LadderShape / ladderShape_m[𝒞] (L E θ) in M using I :=
  ⟪∀ y ∈ L, (∃ x ∈ y, pairIn(x,y,E)) →
      ∃ s, cofinalSequence(s,θ,y) ∧
        ∀ x, (x ∈ y ∧ pairIn(x,y,E)) ↔ ∃ i, pairIn(i,x,s)⟫

/-- Equation (3). A bound b below p(t) must dominate all of U ∩ t.
Requiring the same b for all earlier points matters at limit positions. -/
set_predicate Spaced / spaced_m[𝒞] (P U) in M using I :=
  ⟪∀ t ∈ U, ∀ p, pairIn(t,p,P) → (∃ x ∈ U, x ∈ t) →
    ∃ b ∈ p, ∀ x ∈ U, x ∈ t → (Formula.satisfies_extensionalEq_iff_eq(x,b) ∨ x ∈ b)⟫

/-- Conditions used by the spacing argument. The label of a top is below
each of its earlier neighbours. -/
set_predicate Labelled / labelled_m[𝒞] (L A P) in M using I :=
  ⟪∀ x y, pairIn(x,y,A) → y ∈ L ∧ x ∈ y ∧ ∃ p ∈ x, pairIn(y,p,P)⟫

/-- The part of the assignment that determines the final graph. -/
set_predicate LadderData / ladderData_m[𝒞] (L A P θ) in M using I :=
  ⟪Labelled(L,A,P) ∧ ∀ y ∈ L, (∃ x, pairIn(x,y,A)) →
    ∃ U s, (∀ x, x ∈ U ↔ pairIn(x,y,A)) ∧ Spaced(P,U) ∧
      cofinalSequence(s,θ,y) ∧ isRange(U,s)⟫

end

variable {I : 𝒞.Interpretation M} {L E A P U θ μ x y z p : M.Domain}

/-- A directed edge relation and its symmetric closure. -/
def Symmetrizes (I : 𝒞.Interpretation M) (A E : M.Domain) : Prop :=
  ∀ x y, M.PairMember I x y E ↔ M.PairMember I x y A ∨ M.PairMember I y x A

theorem Spaced.below (space : Spaced I P U) (op : M.IsOrdinal p)
    (hx : M.mem x U) (hy : M.mem y U) (xy : M.mem x y) (label : M.PairMember I y p P) :
    M.mem x p := by
  obtain ⟨b, bp, bound⟩ := space y hy p label ⟨x, hx, xy⟩
  exact (bound x hx xy).elim (fun eq => eq.symm ▸ bp) (op.transitive b bp x)

/-- A test contains no directed edge. -/
theorem Spaced.independent (Z : M.Models ZF) (o : M.IsOrdinal L)
    (labels : Labelled I L A P) (space : Spaced I P U)
    (hx : M.mem x U) (hy : M.mem y U) : ¬ M.PairMember I x y A := by
  intro edge
  obtain ⟨yl, xy, p, px, lab⟩ := labels x y edge
  have ox := (o.mem yl).mem xy
  exact KP.mem_irrefl_d (ZF.modelsKP Z) x
    (ox.transitive p px x (space.below (ox.mem px) hx hy xy lab))

/-- At an interval cut α, a test contains at most one new vertex with an old
neighbour. This is the exceptional-vertex bound used in Lemma 3(ii). -/
theorem Spaced.unique_exceptional (Z : M.Models ZF) (o : M.IsOrdinal L)
    (labels : Labelled I L A P) (space : Spaced I P U) {α : M.Domain}
    (oa : M.IsOrdinal α) (hx : M.mem x U) (hy : M.mem y U)
    (nx : ¬ M.mem x α) (ny : ¬ M.mem y α)
    (oldX : ∃ t, M.mem t α ∧ M.PairMember I t x A)
    (oldY : ∃ t, M.mem t α ∧ M.PairMember I t y A) : x = y := by
  obtain ⟨s, sa, sx⟩ := oldX
  obtain ⟨t, ta, ty⟩ := oldY
  obtain ⟨xl, _, b, bs, xb⟩ := labels s x sx
  obtain ⟨yl, _, c, ct, yc⟩ := labels t y ty
  rcases o.compare_eq_l Z.1 xl yl with eq | xy | yx
  · exact eq
  · have ca := oa.transitive t ta c ct
    exact (nx (oa.transitive c ca x (space.below (oa.mem ca) hx hy xy yc))).elim
  · have ba := oa.transitive s sa b bs
    exact (ny (oa.transitive b ba y (space.below (oa.mem ba) hy hx yx xb))).elim

theorem Labelled.symmetrize (Z : M.Models ZF) (o : M.IsOrdinal L)
    (labels : Labelled I L A P) : ∃ E, Graph I L E ∧ Symmetrizes I A E := by
  obtainₛ E, rel, read := ⟪x, y ∈ L | pairIn(x,y,A) ∨ pairIn(y,x,A)⟫ using I
  have ends a b (h : M.PairMember I a b A) : M.mem a L ∧ M.mem b L := by
    obtain ⟨bl, ab, _⟩ := labels a b h
    exact ⟨o.transitive b bl a ab, bl⟩
  have sym : Symmetrizes I A E := by
    intro a b
    refine ⟨fun h => ((read a b).mp h).2.2, fun h => ?_⟩
    have hb := h.elim (ends a b) (fun e => (ends b a e).symm)
    exact (read a b).mpr ⟨hb.1, hb.2, h⟩
  refine ⟨E, ⟨rel.1, rel.2, ?_, ?_⟩, sym⟩
  · intro a h
    have edge := ((sym a a).mp h).elim id id
    exact KP.mem_irrefl_d (ZF.modelsKP Z) a (labels a a edge).2.1
  · exact fun a b h => (sym b a).mpr (Or.symm ((sym a b).mp h))

theorem Labelled.earlier_iff (Z : M.Models ZF) (o : M.IsOrdinal L)
    (labels : Labelled I L A P) (sym : Symmetrizes I A E) (x y : M.Domain) :
    M.mem x y ∧ M.PairMember I x y E ↔ M.PairMember I x y A := by
  refine ⟨fun h => ((sym x y).mp h.2).resolve_right ?_,
    fun h => ⟨(labels x y h).2.1, (sym x y).mpr (.inl h)⟩⟩
  intro rev
  obtain ⟨xl, yx, _⟩ := labels y x rev
  exact KP.mem_irrefl_d (ZF.modelsKP Z) x ((o.mem xl).transitive y yx x h.1)

theorem LadderData.shape (Z : M.Models ZF) (o : M.IsOrdinal L)
    (data : LadderData I L A P θ) (sym : Symmetrizes I A E) : LadderShape I L E θ := by
  rintro v vl ⟨t, tv, e⟩
  have read := Labelled.earlier_iff Z o data.1 sym
  obtain ⟨U, s, row, _, cof, range⟩ := data.2 v vl ⟨t, (read t v).mp ⟨tv, e⟩⟩
  exact ⟨s, cof, fun a => (read a v).trans ((row a).symm.trans (range a))⟩

theorem LadderData.triangleFree (Z : M.Models ZF) (o : M.IsOrdinal L)
    (data : LadderData I L A P θ) (sym : Symmetrizes I A E) : TriangleFree I E := by
  have peak {a b c} (ac : M.PairMember I a c A) (bc : M.PairMember I b c A)
      (ab : M.PairMember I a b E) : False := by
    obtain ⟨U, _, row, sp, _⟩ := data.2 c (data.1 a c ac).1 ⟨a, ac⟩
    have ha := (row a).mpr ac
    have hb := (row b).mpr bc
    exact ((sym a b).mp ab).elim (sp.independent Z o data.1 ha hb)
      (sp.independent Z o data.1 hb ha)
  have cycle {a b c} (ab : M.PairMember I a b A) (bc : M.PairMember I b c A)
      (ca : M.PairMember I c a A) : False := by
    obtain ⟨al, ca', _⟩ := data.1 c a ca
    have oa := o.mem al
    have ba := oa.transitive c ca' b (data.1 b c bc).2.1
    exact KP.mem_irrefl_d (ZF.modelsKP Z) a (oa.transitive b ba a (data.1 a b ab).2.1)
  intro a b c ab bc ca
  rcases (sym a b).mp ab with h | h
  · rcases (sym b c).mp bc with j | j
    · exact ((sym c a).mp ca).elim (cycle h j) (fun k => peak k j ab)
    · exact peak j h ca
  · rcases (sym c a).mp ca with k | k
    · exact peak h k bc
    · exact ((sym b c).mp bc).elim (fun j => peak k j ab) (fun j => cycle h k j)

/-- The forcing only checks the directed edges in (4). -/
theorem Symmetrizes.columns (sym : Symmetrizes I A E) (cols : Columns I L A θ μ) :
    Columns I L E θ μ := by
  intro g hg
  obtain ⟨f, hf, col⟩ := cols g hg
  refine ⟨f, hf, fun a b edge eq => ?_⟩
  exact ((sym a b).mp edge).elim (fun h => col a b h eq)
    (fun h => (col b a h eq.symm).symm)

theorem Symmetrizes.hits (sym : Symmetrizes I A E) (h : Hits I L A θ) : Hits I L E θ := by
  intro g hg
  obtain ⟨a, b, edge, eq⟩ := h g hg
  exact ⟨a, b, (sym a b).mpr (.inl edge), eq⟩

end Erdos739
