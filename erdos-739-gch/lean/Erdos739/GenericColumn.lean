module

public import Erdos739.GenericGraph

@[expose] public section

/-! # Totality and functionality of the generic columns (Lemmas 4 and 5) -/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {B R z L μ F : M.Domain} {G : M.Domain → Prop}

/-- The local requirements for one column. An absent column contributes
the empty partial map. Both its support and graph length may increase. -/
structure ColumnOrder (M : Structure.{u}) (B R z L μ F : M.Domain) : Prop where
  keep : Persistent M B R z F
  bounds : ∀ p, M.mem p B → p ≠ z → ∀ x c, Occurs F p x c → M.mem x L ∧ M.mem c μ
  unique : ∀ p, M.mem p B → p ≠ z → ∀ x c d, Occurs F p x c → Occurs F p x d → c = d
  dense : ∀ x, M.mem x L → ∀ p, M.mem p B → p ≠ z →
    ∃ q, Below_d M B R z q p ∧ ∃ c, Occurs F q x c

namespace Run
variable (r : Run M B R z G)

include r in
/-- The set met by G is obtained by Separation in the ground model. -/
theorem column_total (table : ColumnOrder M B R z L μ F) (x) (xl : M.mem x L) :
    ∃ p, G p ∧ ∃ c, Occurs F p x c := by
  have Z := ZFC.models_zf_l r.zfc
  obtainₛ D, read := ⟪p ∈ B | ∃ c, Occurs(F,p,x,c)⟫
  have dense : Dense_d M B R z (fun p => M.mem p D) r.b := by
    intro p pb
    obtain ⟨q, qp, has⟩ := table.dense x xl p pb.1 pb.2.1
    exact ⟨q, qp, (read q).mpr ⟨qp.1, has⟩⟩
  obtain ⟨p, hp, pd⟩ := r.gen.meets r.b r.accepted D dense
  exact ⟨p, hp, ((read p).mp pd).2⟩

/-- Any two appearances of an entry agree, even at different stages of
the support growth, since the conditions in G have a common strengthening. -/
theorem column_union (sub : M.MemberSubset μ L) (table : ColumnOrder M B R z L μ F) :
    ∃ f, r.N.IsSetFunctionFromTo (pairs r.extZ) f (r.j L) (r.j μ) ∧ r.Reads F f := by
  obtain ⟨f, rel, read⟩ := r.union_exists (L := L) (T := F) (by
    intro p pb pn x c h
    obtain ⟨xl, cm⟩ := table.bounds p pb pn x c h
    exact ⟨xl, sub c cm⟩)
  have total x (hx : r.N.mem x (r.j L)) :
      ∃ c, r.N.mem c (r.j μ) ∧ Entry_d r.N x c f := by
    obtain ⟨a, al, rfl⟩ := (r.full L x).mp hx
    obtain ⟨p, hp, c, ac⟩ := r.column_total table a al
    obtain ⟨pb, pn⟩ := r.gen.proper p hp
    exact ⟨r.j c, r.mem.mpr (table.bounds p pb pn a c ac).2,
      (r.reads_at read a c).mpr ⟨p, hp, ac⟩⟩
  refine ⟨f, ⟨⟨rel, ?_⟩, ?_, total⟩, read⟩
  · intro a b c ab ac
    obtain ⟨p, hp, x, y, xy, rfl, rfl⟩ := (read a b).mp ab
    obtain ⟨q, hq, x', w, xw, eq, rfl⟩ := (read _ c).mp ac
    have e := r.inj eq
    subst x'
    obtain ⟨s, hs, sp, sq⟩ := r.common hp hq
    obtain ⟨pb, pn⟩ := r.gen.proper p hp
    obtain ⟨qb, qn⟩ := r.gen.proper q hq
    exact congrArg r.j (table.unique s sp.1 sp.2.1 x y w
      (table.keep p pb pn s sp x y xy) (table.keep q qb qn s sq x w xw))
  · intro x
    constructor
    · intro hx
      obtain ⟨c, _, xc⟩ := total x hx
      exact ⟨c, xc⟩
    · rintro ⟨c, xc⟩
      obtain ⟨p, hp, a, d, ad, rfl, _⟩ := (read x c).mp xc
      obtain ⟨pb, pn⟩ := r.gen.proper p hp
      exact r.mem.mpr (table.bounds p pb pn a d ad).1

/-- Bring an edge, two equal table entries and an arbitrary accepted
condition together. This is the local situation to which (4) applies. -/
theorem common_entries {T : M.Domain} {A f : r.N.Domain}
    (edgeRead : r.Reads T A) (colRead : r.Reads F f)
    (edges : Persistent M B R z T) (cols : Persistent M B R z F)
    {x y} (edge : Entry_d r.N (r.j x) (r.j y) A)
    (eq : SameValue (pairs r.extZ) f (r.j x) (r.j y)) {p} (hp : G p) :
    ∃ q, G q ∧ Below_d M B R z q p ∧ Occurs T q x y ∧
      ∃ c, Occurs F q x c ∧ Occurs F q y c := by
  obtain ⟨e, he, xy⟩ := (r.reads_at edgeRead x y).mp edge
  obtain ⟨c, xc, yc⟩ := eq
  obtain ⟨a, ha, x', k, xk, xeq, rfl⟩ := (colRead _ c).mp xc
  have same := r.inj xeq
  subst x'
  obtain ⟨b, hb, yk⟩ := (r.reads_at colRead y k).mp yc
  obtain ⟨v, hv, va, vb⟩ := r.common ha hb
  obtain ⟨u, hu, ue, up⟩ := r.common he hp
  obtain ⟨q, hq, qv, qu⟩ := r.common hv hu
  have step {s t} (hs : G s) (qt : Below_d M B R z q t)
      (ts : Below_d M B R z t s) := below_trans_l r.order (r.gen.proper s hs).1 qt ts
  have keep {s} (hs : G s) := cols s (r.gen.proper s hs).1 (r.gen.proper s hs).2
  exact ⟨q, hq, step hp qu up,
    edges e (r.gen.proper e he).1 (r.gen.proper e he).2 q (step he qu ue) x y xy,
    k, keep ha q (step ha qv va) x k xk, keep hb q (step hb qv vb) y k yk⟩

end Run
end Erdos739.Forcing
