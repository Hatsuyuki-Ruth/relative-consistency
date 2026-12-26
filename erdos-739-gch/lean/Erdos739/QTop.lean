module

public import Erdos739.QInstall

@[expose] public section

/-! # The density of arbitrarily high labels in Q -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}

/-- Spacing and prefix coherence of old tests are local to the old segment. -/
theorem State.Extends.keep (Z : M.Models ZF) (o : M.IsOrdinal p.length)
    (le : q.Extends I p) {F H κ} (tr : M.mem t p.length)
    (read : ∀ x, M.PairMember I x t H ↔ M.PairMember I x t F)
    (old : Sequence I F t κ p.labels p.records) :
    Sequence I H t κ q.labels q.records := by
  obtain ⟨W, f, row, seq, ran, sp, pref⟩ := old
  have sub := (seq.range_isCofinalSubset Z.1 ran).2.1
  refine ⟨W, f, fun x => (row x).trans (read x).symm, seq, ran, ?_, ?_⟩
  · intro x xw c xc
    exact sp x xw c (((le.2 x (o.transitive t tr x (sub x xw))).2.1 c).mp xc)
  · intro η et acc x
    exact ((le.2 η (o.transitive t tr η et)).2.2 x).trans (pref η et acc x)

namespace Added
variable (Z : M.Models ZF) (h : p.Valid I ω θ L) (d : Fresh I θ L p.length b y U)
  (a : Added I p q b y U)
include Z h d a

theorem tops : Tops I θ q.length q.graph q.labels q.records := by
  have le := a.extends_old Z d
  have oy := (d.cofinal Z).1.1
  have or' := oy.mem (d.old Z)
  have ny : ¬ M.mem y p.length := fun yr =>
    KP.mem_irrefl_d (ZF.modelsKP Z) y (oy.transitive _ (d.old Z) y yr)
  have row := a.new_row Z d h
  refine ⟨a.graph, ?_, ⟨a.labels, ?_⟩, ?_, ?_⟩
  · intro x t e
    rcases (a.edge x t).mp e with old | ⟨rfl,xu⟩
    · obtain ⟨tr, xt, c, cx, tc⟩ := h.ladders.1 x t old
      exact ⟨le.1 t tr, xt, c, cx, (a.label t c).mpr (.inl tc)⟩
    · exact ⟨a.len.predecessor_mem, (d.cofinal Z).2.1 x xu, b, (d.points x xu).1,
        (a.label _ b).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro t c e tc te
    by_cases eq : t = y
    · subst t
      have same v (lab : M.PairMember I y v q.labels) : v = b :=
        ((a.label y v).mp lab).elim (fun old => (ny (h.tops.label or' old).1).elim) And.right
      exact (same c tc).trans (same e te).symm
    · have old v (lab : M.PairMember I t v q.labels) : M.PairMember I t v p.labels :=
        ((a.label t v).mp lab).resolve_right (fun ht => eq ht.1)
      exact h.tops.2.2.1.2 t c e (old c tc) (old e te)
  · intro t c tc
    rcases (a.label t c).mp tc with old | ⟨rfl, _⟩
    · obtain ⟨x, xt⟩ := h.tops.2.2.2.1 t c old
      exact ⟨x, (a.edge x t).mpr (.inl xt)⟩
    · exact row.1
  · rintro t ⟨x, xt⟩
    rcases (a.edge x t).mp xt with old | ⟨rfl, _⟩
    · have tr := (h.ladders.1 x t old).1
      obtain ⟨cf, seq⟩ := h.tops.2.2.2.2 t ⟨x,old⟩
      exact ⟨cf, le.keep Z or' tr (le.2 t tr).1 seq⟩
    · obtain ⟨f, seq, ran⟩ := d.enumeration
      exact ⟨d.cf, U, f, row.2, seq, ran, a.spaced Z d h, a.prefixes Z d h⟩

theorem marks (ol : M.IsOrdinal L) : Marks I θ q.length q.graph q.records := by
  intro δ ds cf mark
  have dy : M.mem δ y := ((a.len δ).mp ds).resolve_right fun eq =>
    mark (Z.1.eq_of_same_members δ y eq ▸ (a.new_row Z d h).1)
  have le := a.extends_old Z d
  have dl := ol.transitive y d.bound δ dy
  by_cases old : M.mem δ p.length
  · obtain ⟨C, club, avoid⟩ := h.marks δ old cf fun ⟨x, e⟩ => mark ⟨x,(a.edge x δ).mpr (.inl e)⟩
    refine ⟨C, club, fun η hc ⟨x, e⟩ => ?_⟩
    have er := (ol.mem h.1).transitive δ old η (club.1.1 η hc)
    exact avoid η hc ⟨x, ((le.2 η er).2.2 x).mp e⟩
  obtain ⟨_, seq⟩ := cf.2.1
  obtain ⟨C, club, fresh⟩ := tail Z ol h dl seq.isLimitOrdinal old
  refine ⟨C, club, fun η hc ⟨x,e⟩ => ?_⟩
  rcases (a.record x η).mp e with early | late
  · exact fresh η hc (h.recs.2 η ⟨x,early⟩).1
  · exact d.first δ dy cf ((ol.mem dl).transitive η (club.1.1 η hc) b
      (d.acc_above Z late.1 late.2.1))

end Added

variable {Z : M.Models ZFC} {E : M.Domain}
  (params : Prep.Parameters (pairs Z) ω θ L E)
include params

theorem Added.valid (h : p.Valid (pairs Z) ω θ L)
    (d : Fresh (pairs Z) θ L p.length b y U) (a : Added (pairs Z) p q b y U) :
    q.Valid (pairs Z) ω θ L := by
  have zf := ZFC.models_zf_l Z
  have le := a.extends_old zf d
  have pref := a.prefixes zf d h
  refine ⟨succ_lt zf (length_limit params) d.bound a.len, ⟨y,a.len⟩, a.tops zf h d,
    ⟨a.records, ?_⟩, a.marks zf h d params.lambda.1⟩
  rintro η ⟨x, e⟩
  rcases (a.record x η).mp e with early | ⟨ey, acc, _⟩
  · obtain ⟨er, cf, i, it, seq⟩ := h.recs.2 η ⟨x,early⟩
    exact ⟨le.1 η er, cf, i, it, le.keep zf (params.lambda.1.mem h.1) er (le.2 η er).2.2 seq⟩
  · obtain ⟨f, seq, ran⟩ := d.enumeration
    obtain ⟨i, it, V, g, cut, cg, rg⟩ := cofinal_prefix zf seq ran ey acc
    have rules := cut_rules (params.lambda.1.mem d.bound) ey (a.spaced zf d h) pref cut
    exact ⟨(a.len η).mpr (.inl ey), countable_cofinality params it cg rg, i, it, V, g,
      fun t => (cut t).trans (pref η ey acc t).symm, cg, rg, rules⟩

/-- Starting with any assignment, adjoin one top above the prescribed
bound and record exactly its proper accumulation prefixes. -/
theorem State.Valid.add_top (h : Valid (pairs Z) ω θ L p) (xl : M.mem x L) :
    ∃ q : State M, q.Valid (pairs Z) ω θ L ∧ q.Extends (pairs Z) p ∧
      ∃ b y U, M.mem x b ∧ Fresh (pairs Z) θ L p.length b y U ∧
        Added (pairs Z) p q b y U ∧ M.PairMember (pairs Z) y b q.labels := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨b,y,U,xb,d⟩ := fresh_exists params h.1 xl
  obtain ⟨q,a⟩ := install zf params.lambda.1 h d
  exact ⟨q, a.valid params h d, a.extends_old zf d, b,y,U,xb,d,a,
    (a.label y b).mpr (.inr ⟨rfl,rfl⟩)⟩

end Erdos739.Q
