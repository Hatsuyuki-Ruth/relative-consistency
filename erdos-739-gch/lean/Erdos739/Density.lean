module

public import Erdos739.GenericColumn

@[expose] public section

/-!
# From the two density arguments to the graph in a generic extension

All the hypotheses in `HitDensity` and `Bookkeeping` concern the ground
order, ground tables and forcing decisions. A name need only be forced to
be a function below a condition. The truth lemma lets us treat every
function in the extension.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel

universe u
variable {M : Structure.{u}} {B R z L θ μ T S : M.Domain} {G : M.Domain → Prop}

/-- A single condition forces the two entries of the name τ to be the
same old value. Each Nentry uses the check-name base b. -/
set_predicate AgreesAt / agreesAt_m (B R z b τ x y p) in M :=
  ⟪∃ k, nentry_sat_l(B,R,z,b,τ,x,k,p) ∧ nentry_sat_l(B,R,z,b,τ,y,k,p)⟫

set_predicate Collision / collision_m (B R z T b τ p) in M :=
  ⟪∃ x y, Occurs(T,p,x,y) ∧ AgreesAt(B,R,z,b,τ,x,y,p)⟫

/-- The name is forced at p to map the old L into the old θ, with check
names based at b. We work on a cone below both b and p. -/
def MapName (M : Structure.{u}) (B R z L θ b p τ : M.Domain) : Prop :=
  ∃ t w, Check_d M b L t ∧ Check_d M b θ w ∧ Fn_name_d M B R z p t w τ

/-- The density goal of Sections 5–7. -/
def HitDensity (M : Structure.{u}) (B R z L θ T : M.Domain) : Prop :=
  ∀ b p τ, M.mem b B → M.mem p B → MapName M B R z L θ b p τ →
    ∀ q, Below_d M B R z q b → Below_d M B R z q p →
      Dense_d M B R z (Collision B R z T b τ) q

/-- The local consequence of (4) after moving up to the full order.
Deciding the common value can require a further strengthening. -/
def Respects (M : Structure.{u}) (B R z T F b τ q : M.Domain) : Prop :=
  ∀ p, Below_d M B R z p q → ∀ x y, Occurs T p x y →
    (∃ c, Occurs F p x c ∧ Occurs F p y c) →
    Dense_d M B R z (AgreesAt B R z b τ x y) p

/-- The obligation from Section 4 at the last stage. A single table F
works throughout the cone. Its entries belong to the ground model. -/
def Bookkeeping (M : Structure.{u}) (B R z L θ μ T : M.Domain) : Prop :=
  ∀ b p τ, M.mem b B → M.mem p B → MapName M B R z L θ b p τ →
    ∀ q, Below_d M B R z q b → Below_d M B R z q p →
      ∃ F, ColumnOrder M B R z L μ F ∧ Respects M B R z T F b τ q

namespace Run
variable (r : Run M B R z G)

theorem name_for_map {g : r.N.Domain}
    (hg : r.N.IsSetFunctionFromTo (pairs r.extZ) g (r.j L) (r.j θ)) :
    ∃ τ p q, Qval_d M B R z G τ g ∧ G p ∧ MapName M B R z L θ r.b p τ ∧
      G q ∧ Below_d M B R z q r.b ∧ Below_d M B R z q p := by
  obtain ⟨τ, _, val⟩ := value_name_l g
  have kp := ZF.modelsKP (ZFC.models_zf_l r.extZ)
  obtain ⟨p, t, w, hp, ct, cw, typed⟩ := fn_name_of_value_l
    (ZFC.models_zf_l r.zfc) r.order r.gen r.accepted r.j r.ground val (fn0_of_function_l kp hg)
  obtain ⟨q, hq, qb, qp⟩ := r.common r.accepted hp
  exact ⟨τ, p, q, val, hp, ⟨t, w, ct, cw, typed⟩, hq, qb, qp⟩

theorem same_of_decision {g : r.N.Domain} {τ p x y : M.Domain}
    (val : Qval_d M B R z G τ g) (hp : G p) (same : AgreesAt B R z r.b τ x y p) :
    SameValue (pairs r.extZ) g (r.j x) (r.j y) := by
  obtain ⟨k, xk, yk⟩ := same
  have truth := nentry_truth_l (ZFC.models_zf_l r.zfc) r.order r.gen r.accepted val r.j r.checks
  exact ⟨r.j k, (truth x k).mp ⟨p, hp, xk⟩, (truth y k).mp ⟨p, hp, yk⟩⟩

/-- The dense class of decisions is a set of the ground model. -/
theorem same_of_dense {g : r.N.Domain} {τ p x y : M.Domain}
    (val : Qval_d M B R z G τ g) (hp : G p)
    (dense : Dense_d M B R z (AgreesAt B R z r.b τ x y) p) :
    SameValue (pairs r.extZ) g (r.j x) (r.j y) := by
  have Z := ZFC.models_zf_l r.zfc
  let b := r.b
  obtainₛ D, spec := ⟪s ∈ B | AgreesAt(B,R,z,b,τ,x,y,s)⟫
  have meet : Dense_d M B R z (fun s => M.mem s D) p := by
    intro t tp
    obtain ⟨s, st, eq⟩ := dense t tp
    exact ⟨s, st, (spec s).mpr ⟨st.1, eq⟩⟩
  obtain ⟨s, hs, sd⟩ := r.gen.meets p hp D meet
  exact r.same_of_decision val hs ((spec s).mp sd).2

/-- Every θ-valued map in the extension is monochromatic on some edge. -/
theorem hits {A : r.N.Domain} (read : r.Reads T A)
    (dense : HitDensity M B R z L θ T) : Hits (pairs r.extZ) (r.j L) A (r.j θ) := by
  intro g hg
  obtain ⟨τ, p, q, val, hp, typed, hq, qb, qp⟩ := r.name_for_map hg
  have Z := ZFC.models_zf_l r.zfc
  let b := r.b
  obtainₛ D, spec := ⟪s ∈ B | Collision(B,R,z,T,b,τ,s)⟫
  have meet : Dense_d M B R z (fun s => M.mem s D) q := by
    intro t tq
    obtain ⟨s, st, hit⟩ := dense b p τ (r.gen.proper b r.accepted).1
      (r.gen.proper p hp).1 typed q qb qp t tq
    exact ⟨s, st, (spec s).mpr ⟨st.1, hit⟩⟩
  obtain ⟨s, hs, sd⟩ := r.gen.meets q hq D meet
  obtain ⟨_, x, y, edge, eq⟩ := (spec s).mp sd
  exact ⟨r.j x, r.j y, (r.reads_at read x y).mpr ⟨s, hs, edge⟩, r.same_of_decision val hs eq⟩

/-- Equation (4) on the full order yields equation (1) in the extension. -/
theorem columns {A : r.N.Domain} (read : r.Reads T A)
    (sub : M.MemberSubset μ L) (edges : Persistent M B R z T)
    (book : Bookkeeping M B R z L θ μ T) :
    Columns (pairs r.extZ) (r.j L) A (r.j θ) (r.j μ) := by
  intro g hg
  obtain ⟨τ, p, q, val, hp, typed, hq, qb, qp⟩ := r.name_for_map hg
  obtain ⟨F, table, respects⟩ := book r.b p τ (r.gen.proper r.b r.accepted).1
    (r.gen.proper p hp).1 typed q qb qp
  obtain ⟨f, hf, col⟩ := r.column_union sub table
  refine ⟨f, hf, fun a c edge eq => ?_⟩
  obtain ⟨_, _, x, y, _, rfl, rfl⟩ := (read a c).mp edge
  obtain ⟨s, hs, sq, xy, same⟩ := r.common_entries read col edges table.keep edge eq hq
  exact r.same_of_dense val hs (respects s sq x y xy same)

end Run
end Erdos739.Forcing
