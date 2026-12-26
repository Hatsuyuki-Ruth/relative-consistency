module

public import Erdos739.GenericUnion

@[expose] public section

/-!
# The generic graph

T and S give the local earlier-neighbour relations and label tables.
Only end extension is used here. Once a top appears, its earlier neighbours
and their labels are fixed. Later vertices may still be adjacent to it.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {B R z L θ T S : M.Domain} {G : M.Domain → Prop}

/-- The part of the definition of Q inherited by P_α and needed to read
the generic graph. No assertion about the final model occurs here. -/
def GraphOrder (Z : M.Models ZFC) (B R z L θ T S : M.Domain) : Prop :=
  ∀ p, M.mem p B → p ≠ z → ∃ ρ A P,
    M.mem ρ L ∧ LadderData (pairs Z) ρ A P θ ∧
    (∀ t k, Entry_d M t k P → M.mem t ρ ∧ M.mem k t) ∧
    (∀ x y, Occurs T p x y ↔ Entry_d M x y A) ∧
    (∀ t k, Occurs S p t k ↔ Entry_d M t k P) ∧
    ∀ q, Below_d M B R z q p →
      (∀ x y, M.mem y ρ → (Occurs T q x y ↔ Entry_d M x y A)) ∧
      (∀ t k, M.mem t ρ → (Occurs S q t k ↔ Entry_d M t k P))

/-- The table of directed edges is monotone under strengthening. -/
def Persistent (M : Structure.{u}) (B R z T : M.Domain) : Prop :=
  ∀ p, M.mem p B → p ≠ z → ∀ q, Below_d M B R z q p →
    ∀ a c, Occurs T p a c → Occurs T q a c

variable {Z : M.Models ZFC}

theorem GraphOrder.edges (graph : GraphOrder Z B R z L θ T S) : Persistent M B R z T := by
  intro p pb pn q qp x y h
  obtain ⟨_, _, _, _, data, _, read, _, ext⟩ := graph p pb pn
  have xy := (read x y).mp h
  exact ((ext q qp).1 x y (data.1 x y xy).1).mpr xy

theorem GraphOrder.labels (graph : GraphOrder Z B R z L θ T S) : Persistent M B R z S := by
  intro p pb pn q qp t k h
  obtain ⟨_, _, _, _, _, lab, _, read, ext⟩ := graph p pb pn
  have tk := (read t k).mp h
  exact ((ext q qp).2 t k (lab t k tk).1).mpr tk

namespace Run
variable (r : Run M B R z G)

/-- If all extensions of p give the same answer, that answer is final.
The condition recording an entry of the union may be different from p. -/
theorem fixed {F : r.N.Domain} {p a c : M.Domain} {Q : Prop}
    (hp : G p) (read : r.Reads T F) (keep : Persistent M B R z T)
    (old : ∀ q, Below_d M B R z q p → (Occurs T q a c ↔ Q)) :
    Entry_d r.N (r.j a) (r.j c) F ↔ Q := by
  rw [r.reads_at read]
  obtain ⟨pb, pn⟩ := r.gen.proper p hp
  constructor
  · rintro ⟨s, hs, found⟩
    obtain ⟨q, _, qp, qs⟩ := r.common hp hs
    obtain ⟨sb, sn⟩ := r.gen.proper s hs
    exact (old q qp).mp (keep s sb sn q qs a c found)
  · exact fun h => ⟨p, hp, (old p (below_refl_l r.order pb pn)).mpr h⟩

private theorem lift_spacing {P U : M.Domain} {F : r.N.Domain}
    (read : r.Reads S F) (sp : Spaced (pairs r.zfc) P U)
    (stable : ∀ t, M.mem t U → ∀ k,
      Entry_d r.N (r.j t) (r.j k) F → Entry_d M t k P) :
    Spaced (pairs r.extZ) F (r.j U) := by
  rintro a ha b ab ⟨x, hx, xa⟩
  obtain ⟨p, hp, t, k, ent, rfl, rfl⟩ := (read a b).mp ab
  obtain ⟨v, hv, rfl⟩ := (r.full U x).mp hx
  have ht := r.mem.mp ha
  obtain ⟨d, dk, bound⟩ := sp t ht k (stable t ht k ab) ⟨v, hv, r.mem.mp xa⟩
  refine ⟨r.j d, r.mem.mpr dk, fun u hu ut => ?_⟩
  obtain ⟨w, hw, rfl⟩ := (r.full U u).mp hu
  exact (bound w hw (r.mem.mp ut)).imp (congrArg r.j) r.mem.mpr

/-- The check image of the old ladder still enumerates exactly the row of
the generic directed edge relation. -/
private theorem lift_row {A P : r.N.Domain} {p ρ D F x y : M.Domain}
    (graph : GraphOrder r.zfc B R z L θ T S) (read : r.Reads T A) (labs : r.Reads S P)
    (hp : G p) (o : M.IsOrdinal ρ) (data : LadderData (pairs r.zfc) ρ D F θ)
    (edge : Entry_d M x y D) (ext : ∀ q, Below_d M B R z q p →
      (∀ u v, M.mem v ρ → (Occurs T q u v ↔ Entry_d M u v D)) ∧
      (∀ t k, M.mem t ρ → (Occurs S q t k ↔ Entry_d M t k F))) :
    ∃ U s, (∀ u, r.N.mem u U ↔ Entry_d r.N u (r.j y) A) ∧
      Spaced (pairs r.extZ) P U ∧
      r.N.IsCofinalOrdinalSequence (pairs r.extZ) s (r.j θ) (r.j y) ∧
      r.N.IsRangeOf (pairs r.extZ) U s := by
  have yr := (data.1 x y edge).1
  obtain ⟨U, f, row, space, cof, ran⟩ := data.2 y yr ⟨x, edge⟩
  have finalRow t : Entry_d r.N (r.j t) (r.j y) A ↔ Entry_d M t y D :=
    r.fixed hp read graph.edges (fun q qp => (ext q qp).1 t y yr)
  refine ⟨r.j U, r.j f, ?_, r.lift_spacing labs space ?_,
    image_cofinal_sequence_l (ZFC.models_zf_l r.zfc) (ZFC.models_zf_l r.extZ)
      r.j r.inj r.full cof, ?_⟩
  · intro u
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := (r.full U u).mp h
      exact (finalRow t).mpr ((row t).mp ht)
    · intro h
      obtain ⟨_, _, t, _, _, rfl, _⟩ := (read u _).mp h
      exact r.mem.mpr ((row t).mpr ((finalRow t).mp h))
  · intro t ht k
    have tr := o.transitive y yr t (data.1 t y ((row t).mp ht)).2.1
    exact (r.fixed hp labs graph.labels (fun q qp => (ext q qp).2 t k tr)).mp
  · intro u
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := (r.full U u).mp h
      obtain ⟨i, it⟩ := (ran t).mp ht
      exact ⟨r.j i, r.entry.mp it⟩
    · rintro ⟨i, iu⟩
      obtain ⟨j, t, jt, _, rfl⟩ := r.pull iu
      exact r.mem.mpr ((ran t).mpr ⟨j, jt⟩)

/-- Construct both sets in the extension and verify the ladder rules there. -/
theorem graph_union (o : M.IsOrdinal L) (graph : GraphOrder r.zfc B R z L θ T S) :
    ∃ A P, r.Reads T A ∧ LadderData (pairs r.extZ) (r.j L) A P (r.j θ) := by
  have edgeBound p (pb : M.mem p B) (pn : p ≠ z) x y (h : Occurs T p x y) : M.mem x L ∧ M.mem y L := by
    obtain ⟨ρ, _, _, rl, data, _, row, _⟩ := graph p pb pn
    obtain ⟨yr, xy, _⟩ := data.1 x y ((row x y).mp h)
    have yl := o.transitive ρ rl y yr
    exact ⟨o.transitive y yl x xy, yl⟩
  have labBound p (pb : M.mem p B) (pn : p ≠ z) x y (h : Occurs S p x y) : M.mem x L ∧ M.mem y L := by
    obtain ⟨ρ, _, _, rl, _, lab, _, row, _⟩ := graph p pb pn
    obtain ⟨xr, yx⟩ := lab x y ((row x y).mp h)
    have xl := o.transitive ρ rl x xr
    exact ⟨xl, o.transitive x xl y yx⟩
  obtain ⟨A, _, read⟩ := r.union_exists edgeBound
  obtain ⟨P, _, labs⟩ := r.union_exists labBound
  refine ⟨A, P, read, ?_, ?_⟩
  · intro u v h
    obtain ⟨p, hp, x, y, e, rfl, rfl⟩ := (read u v).mp h
    obtain ⟨pb, pn⟩ := r.gen.proper p hp
    obtain ⟨ρ, _, _, rl, data, _, row, labels, _⟩ := graph p pb pn
    obtain ⟨yr, xy, k, kx, label⟩ := data.1 x y ((row x y).mp e)
    exact ⟨r.mem.mpr (o.transitive ρ rl y yr), r.mem.mpr xy, r.j k, r.mem.mpr kx,
      (r.reads_at labs y k).mpr ⟨p, hp, (labels y k).mpr label⟩⟩
  · rintro v _ ⟨u, h⟩
    obtain ⟨p, hp, x, y, e, rfl, rfl⟩ := (read u v).mp h
    obtain ⟨pb, pn⟩ := r.gen.proper p hp
    obtain ⟨_, _, _, rl, data, _, row, _, ext⟩ := graph p pb pn
    exact r.lift_row graph read labs hp (o.mem rl) data ((row x y).mp e) ext

end Run
end Erdos739.Forcing
