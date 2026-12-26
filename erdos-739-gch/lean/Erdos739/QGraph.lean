module

public import Erdos739.QSize
public import Erdos739.Projection

@[expose] public section

/-!
# Reading the graph in an order projecting to Q

The same construction works in Q itself and after adjoining columns.
The exact lifting clause of the projection is needed for density, while
monotonicity alone gives the fixed rows of the generic graph.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing

variable {Z : M.Models ZFC} {ω θ L E B R z C V w π T S : M.Domain}
  (O : Presentation (pairs Z) ω θ L C V w) (proj : Projection M B R z C V w π)

/-- X and Y are the two tables used by the generic union construction. -/
def Tables (M : Structure.{u}) (B z π X Y : M.Domain) : Prop :=
  ∀ x, M.mem x B → x ≠ z → ∀ c, Entry_d M x c π → ∀ p : State M, p.Code c →
    (∀ a t, Occurs X x a t ↔ Entry_d M a t p.graph) ∧
    (∀ t b, Occurs Y x t b ↔ Entry_d M t b p.labels)

include O proj

theorem Presentation.tables (o : M.IsOrdinal L) : ∃ T S, Tables M B z π T S := by
  let I := pairs Z
  have zf := ZFC.models_zf_l Z
  obtain ⟨X, sq⟩ := ZF.exists_cartesianProduct zf I L L
  obtain ⟨Y, pow⟩ := ZF.exists_powerSet zf X
  obtainₛ U, both := ⟪B ∪ Y⟫
  obtainₛ T, _relT, readT := ⟪x, F ∈ U | ∃ c ρ P D, entry_sat_l(x,c,π) ∧ Pack(c,ρ,F,P,D)⟫ using I
  obtainₛ S, _relS, readS := ⟪x, P ∈ U | ∃ c ρ F D, entry_sat_l(x,c,π) ∧ Pack(c,ρ,F,P,D)⟫ using I
  refine ⟨T, S, fun x xb xn c xc p pc => ?_⟩
  obtain ⟨cc, cn⟩ := proj.maps x c xb xn xc
  obtain ⟨s, sc, hs⟩ := O.unpack cc cn
  have eq := pc.unique sc
  subst s
  obtain ⟨f, g, _⟩ := hs.tables zf o sq (o.transitive _ hs.1)
  have xu := (both x).mpr (.inl xb)
  have xt : Entry_d M x p.graph T := (readT x _).mpr
    ⟨xu, (both _).mpr (.inr ((pow _).mpr f)), c, _, _, _, xc, pc⟩
  have xs : Entry_d M x p.labels S := (readS x _).mpr
    ⟨xu, (both _).mpr (.inr ((pow _).mpr g)), c, _, _, _, xc, pc⟩
  have keep {d} {q : State M} (xd : Entry_d M x d π) (qd : q.Code d) :
      q.Valid I ω θ L ∧ p.Extends I q := by
    obtain ⟨dc, dn⟩ := proj.maps x d xb xn xd
    obtain ⟨v, vd, hv⟩ := O.unpack dc dn
    have eq := qd.unique vd
    subst v
    exact ⟨hv, O.le pc qd (proj.mono x d xb xn xd x c (below_refl_l proj.big xb xn) xc).2.2⟩
  constructor
  · intro a t
    refine ⟨?_, fun e => ⟨_,xt,e⟩⟩
    rintro ⟨F,xF,e⟩
    obtain ⟨_,_,d,ρ,P,D,xd,code⟩ := (readT x F).mp xF
    obtain ⟨h,le⟩ := keep (q := ⟨ρ,F,P,D⟩) xd code
    exact ((le.2 t (h.ladders.1 a t e).1).1 a).mpr e
  · intro t b
    refine ⟨?_, fun e => ⟨_,xs,e⟩⟩
    rintro ⟨P,xP,e⟩
    obtain ⟨_,_,d,ρ,F,D,xd,code⟩ := (readS x P).mp xP
    obtain ⟨h,le⟩ := keep (q := ⟨ρ,F,P,D⟩) xd code
    exact ((le.2 t (h.tops.label (o.mem h.1) (y := t) (b := b) e).1).2.1 b).mpr e

theorem Presentation.graph_order (o : M.IsOrdinal L) (tables : Tables M B z π T S) :
    GraphOrder Z B R z L θ T S := by
  intro x xb xn
  obtain ⟨c,xc⟩ := proj.total x xb xn
  obtain ⟨cc,cn⟩ := proj.maps x c xb xn xc
  obtain ⟨p,pc,h⟩ := O.unpack cc cn
  obtain ⟨edge,lab⟩ := tables x xb xn c xc p pc
  refine ⟨_, _, _, h.1, h.ladders, fun _ _ e => h.tops.label (o.mem h.1) e,
    edge, lab, fun v vx => ?_⟩
  obtain ⟨d,vd⟩ := proj.total v vx.1 vx.2.1
  have dc := proj.mono x c xb xn xc v d vx vd
  obtain ⟨q,qd,_⟩ := O.unpack dc.1 dc.2.1
  have le := O.le qd pc dc.2.2
  obtain ⟨e,l⟩ := tables v vx.1 vx.2.1 d vd q qd
  exact ⟨fun a t tr => (e a t).trans ((le.2 t tr).1 a),
    fun t b tr => (l t b).trans ((le.2 t tr).2.1 b)⟩

set_predicate High / high_m (S γ x) in M :=
  ⟪∃ y b, γ ∈ b ∧ Occurs(S,x,y,b)⟫

theorem Presentation.high (params : Prep.Parameters (pairs Z) ω θ L E)
    (tables : Tables M B z π T S) {γ : M.Domain} (gl : M.mem γ L) (start : M.Domain) :
    Dense_d M B R z (High S γ) start := by
  intro x hx
  obtain ⟨c, xc⟩ := proj.total x hx.1 hx.2.1
  obtain ⟨cc, cn⟩ := proj.maps x c hx.1 hx.2.1 xc
  obtain ⟨p, pc, hp⟩ := O.unpack cc cn
  obtain ⟨q,hq,le,b,y,_,gb,_,_,yb⟩ := hp.add_top params gl
  obtain ⟨d,qd⟩ := q.code_exists (ZFC.models_zf_l Z)
  obtain ⟨v,vx,vd⟩ := proj.lift x c hx.1 hx.2.1 xc d (O.below qd hq pc hp le)
  exact ⟨v, vx, y, b, gb, ((tables v vx.1 vx.2.1 d vd q qd).2 y b).mpr yb⟩

omit O proj in
theorem identity (zf : M.Models ZF) (order : Cond_order_d M B R z) :
    ∃ π, Projection M B R z B R z π := by
  obtainₛ π, _rel, read := ⟪x, y ∈ B | x = y⟫ using (kp_pair_l (ZF.modelsKP zf))
  have same {x y} (xy : Entry_d M x y π) : x = y := ((read x y).mp xy).2.2
  have diag x (xb : M.mem x B) := (read x x).mpr ⟨xb,xb,rfl⟩
  refine ⟨π,order,order,fun x xb _ => ⟨x,diag x xb⟩, ?_, ?_, ?_⟩
  · intro x y xb xn xy
    exact same xy ▸ (show M.mem x B ∧ x ≠ z from ⟨xb,xn⟩)
  · intro x y _ _ xy v d vx vd
    exact same xy ▸ same vd ▸ vx
  · intro x y _ _ xy d dy
    exact ⟨d, (same xy).symm ▸ dy, diag d dy.1⟩

end Erdos739.Q
