module

public import Erdos739.GraphConclusion
public import Erdos739.Forcing
public import YesMetaZFC.Model.Forcing.Ground.Regularity
public import YesMetaZFC.Model.Forcing.Ground.CheckPool
public import YesMetaZFC.Model.Forcing.Extension.GenericSet
public import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism

@[expose] public section

/-!
# Reading tables in a generic extension

A ground set T codes pairs (p,t) where t is the table carried by p.
A table may be absent at p, as when a column index lies outside the support of p.
The relation read in the extension is a set there by Separation from the
ground square using the internal generic set. Both directions of the
entry equation are needed to reason about newly added functions.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel

universe u
variable {M : Structure.{u}} {B R z : M.Domain} {G : M.Domain → Prop}

set_predicate Occurs / occurs_m (T p a c) in M :=
  ⟪∃ t, entry_sat_l(p,t,T) ∧ entry_sat_l(a,c,t)⟫

/-- A generic extension together with a choice of check map. -/
structure Run (M : Structure.{u}) (B R z : M.Domain) (G : M.Domain → Prop) where
  zfc : M.Models ZFC
  order : Cond_order_d M B R z
  gen : Generic_d M B R z G
  b : M.Domain
  accepted : G b
  j : M.Domain → Name_quot_l M B R z G
  checks : ∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)
  full : ∀ a y, y ∈ j a ↔ ∃ x, M.mem x a ∧ j x = y
  inj : Function.Injective j

theorem run_exists (Z : M.Models ZFC) (O : Cond_order_d M B R z)
    (gen : Generic_d M B R z G) : Nonempty (Run M B R z G) := by
  obtain ⟨b, hb⟩ := gen.inhabited
  obtain ⟨j, hv, full, inj⟩ := check_map_l O (ZFC.models_zf_l Z) gen hb
  exact ⟨⟨Z, O, gen, b, hb, j, hv, full, inj⟩⟩

namespace Run
variable (r : Run M B R z G)

noncomputable abbrev N := extension_l M (ZFC.models_zf_l r.zfc) B R z G
theorem extZ : r.N.Models ZFC := preserves_zfc_l r.order r.zfc r.gen
theorem ground (a) : Gval_d M B R z G a (r.j a) :=
  (gval_check_map_l r.order (ZFC.models_zf_l r.zfc) r.gen r.accepted r.j r.checks a _).mpr rfl

theorem mem {a b} : r.N.mem (r.j a) (r.j b) ↔ M.mem a b :=
  image_member_l (N := r.N) r.j r.inj r.full

theorem entry {a b F} : Entry_d M a b F ↔ Entry_d r.N (r.j a) (r.j b) (r.j F) :=
  image_entry_iff_l (N := r.N) r.j r.inj r.full
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l r.zfc))) r.extZ.1 a b F

theorem pull {a b F} (h : Entry_d r.N a b (r.j F)) :
    ∃ x y, Entry_d M x y F ∧ r.j x = a ∧ r.j y = b :=
  image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l r.zfc)) r.extZ.1 r.j r.inj r.full h

theorem omega {ω} (hw : M.IsOmega ω) : r.N.IsOmega (r.j ω) :=
  image_omega_kp_l r.j r.inj r.full (ZFC.models_zf_l r.zfc)
    (ZF.modelsKP (ZFC.models_zf_l r.extZ)) hw

include r in
theorem common {p q} (hp : G p) (hq : G q) :
    ∃ t, G t ∧ Below_d M B R z t p ∧ Below_d M B R z t q := by
  obtain ⟨t, ht, tp, tq⟩ := r.gen.directed p q hp hq
  obtain ⟨tb, tn⟩ := r.gen.proper t ht
  exact ⟨t, ht, ⟨tb, tn, tp⟩, tb, tn, tq⟩

/-- Exact entry equation, also at arguments that need not be old a priori. -/
def Reads (T : M.Domain) (A : r.N.Domain) : Prop :=
  ∀ x y, Entry_d r.N x y A ↔
    ∃ p, G p ∧ ∃ a c, Occurs T p a c ∧ r.j a = x ∧ r.j c = y

theorem reads_at {T A} (read : r.Reads T A) (a c) :
    Entry_d r.N (r.j a) (r.j c) A ↔ ∃ p, G p ∧ Occurs T p a c := by
  rw [read]
  constructor
  · rintro ⟨p, hp, x, y, hxy, eqx, eqy⟩
    exact ⟨p, hp, r.inj eqx ▸ r.inj eqy ▸ hxy⟩
  · exact fun ⟨p, hp, h⟩ => ⟨p, hp, a, c, h, rfl, rfl⟩

/-- The union of the tables is a set in the quotient model. -/
theorem union_exists {L T : M.Domain}
    (bounds : ∀ p, M.mem p B → p ≠ z → ∀ a c, Occurs T p a c → M.mem a L ∧ M.mem c L) :
    ∃ A, r.N.IsSetRelation (pairs r.extZ) A ∧ r.Reads T A := by
  have Z := r.extZ
  have zf := ZFC.models_zf_l Z
  obtain ⟨H, generic, _⟩ := r.gen.value_set_l (ZFC.models_zf_l r.zfc) r.order r.j r.ground
  let V := r.j L
  let S := r.j T
  let I := pairs Z
  obtainₛ A, rel, spec := ⟪x, y ∈ V | ∃ p ∈ H, Occurs(S,p,x,y)⟫ using I
  refine ⟨A, rel.1, fun x y => ?_⟩
  constructor
  · intro edge
    obtain ⟨_, _, q, hq, t, qt, xy⟩ := (spec x y).mp edge
    obtain ⟨p, hp, rfl⟩ := (generic q).mp hq
    obtain ⟨p', u, pu, ep, rfl⟩ := r.pull qt
    obtain ⟨a, c, ac, ax, cy⟩ := r.pull xy
    exact ⟨p, hp, a, c, ⟨u, r.inj ep ▸ pu, ac⟩, ax, cy⟩
  · rintro ⟨p, hp, a, c, h, rfl, rfl⟩
    obtain ⟨al, cl⟩ := bounds p (r.gen.proper p hp).1 (r.gen.proper p hp).2 a c h
    obtain ⟨u, pu, ac⟩ := h
    exact (spec _ _).mpr ⟨r.mem.mpr al, r.mem.mpr cl,
      r.j p, (generic _).mpr ⟨p, hp, rfl⟩, r.j u, r.entry.mp pu, r.entry.mp ac⟩

end Run
end Erdos739.Forcing
