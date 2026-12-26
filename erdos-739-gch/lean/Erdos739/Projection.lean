module

public import Erdos739.GenericUnion

@[expose] public section

/-!
# The decision consequence of Lemma 4

Assume the restriction of conditions has the exact lifting property.
The smaller generic is the upward closure of the projected filter. Over a
countable ground model, a decision about a name interpreted in that smaller
generic is already forced by the restriction of the deciding condition.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {B R z C S w π : M.Domain}

/-- Both orders and the graph of the restriction map are ground sets.
B is the full order and C an earlier stage. -/
structure Projection (M : Structure.{u}) (B R z C S w π : M.Domain) : Prop where
  big : Cond_order_d M B R z
  small : Cond_order_d M C S w
  total : ∀ p, M.mem p B → p ≠ z → ∃ a, Entry_d M p a π
  maps : ∀ p a, M.mem p B → p ≠ z → Entry_d M p a π → M.mem a C ∧ a ≠ w
  mono : ∀ p a, M.mem p B → p ≠ z → Entry_d M p a π →
    ∀ q c, Below_d M B R z q p → Entry_d M q c π → Below_d M C S w c a
  lift : ∀ p a, M.mem p B → p ≠ z → Entry_d M p a π →
    ∀ c, Below_d M C S w c a → ∃ q, Below_d M B R z q p ∧ Entry_d M q c π

def Projected (M : Structure.{u}) (π C S : M.Domain) (G : M.Domain → Prop) (a : M.Domain) : Prop :=
  M.mem a C ∧ ∃ p, G p ∧ ∃ c, Entry_d M p c π ∧ Entry_d M c a S

namespace Projection
variable (proj : Projection M B R z C S w π)
include proj

theorem member {G} (gen : Generic_d M B R z G) {p a} (hp : G p) (pa : Entry_d M p a π) :
    Projected M π C S G a := by
  obtain ⟨pb, pn⟩ := gen.proper p hp
  have ac := (proj.maps p a pb pn pa).1
  exact ⟨ac, p, hp, a, pa, proj.small.refl a ac⟩

theorem generic (zf : M.Models ZF) {G} (gen : Generic_d M B R z G) :
    Generic_d M C S w (Projected M π C S G) := by
  constructor
  · rintro a ⟨ac, p, hp, c, pc, ca⟩
    obtain ⟨pb, pn⟩ := gen.proper p hp
    obtain ⟨cc, cn⟩ := proj.maps p c pb pn pc
    exact ⟨ac, fun eq => cn (proj.small.zero c cc (eq ▸ ca))⟩
  · obtain ⟨p, hp⟩ := gen.inhabited
    obtain ⟨pb, pn⟩ := gen.proper p hp
    obtain ⟨a, pa⟩ := proj.total p pb pn
    exact ⟨a, proj.member gen hp pa⟩
  · rintro a d ⟨ac, p, hp, c, pc, ca⟩ dc ad
    obtain ⟨pb, pn⟩ := gen.proper p hp
    have cc := (proj.maps p c pb pn pc).1
    exact ⟨dc, p, hp, c, pc, proj.small.trans c a d cc ac dc ca ad⟩
  · rintro a d ⟨ac, p, hp, c, pc, ca⟩ ⟨dc, q, hq, e, qe, ed⟩
    obtain ⟨t, ht, tp, tq⟩ := gen.directed p q hp hq
    obtain ⟨tb, tn⟩ := gen.proper t ht
    obtain ⟨v, tv⟩ := proj.total t tb tn
    have above {p c a} (hp : G p) (tp : Entry_d M t p R) (pc : Entry_d M p c π)
        (ac : M.mem a C) (ca : Entry_d M c a S) : Entry_d M v a S := by
      obtain ⟨pb, pn⟩ := gen.proper p hp
      have vc := proj.mono p c pb pn pc t v ⟨tb, tn, tp⟩ tv
      exact proj.small.trans v c a vc.1 (proj.maps p c pb pn pc).1 ac vc.2.2 ca
    exact ⟨v, proj.member gen ht tv, above hp tp pc ac ca, above hq tq qe dc ed⟩
  · rintro a ⟨ac, p, hp, c, pc, ca⟩ D dense
    obtainₛ U, read := ⟪q ∈ B | ∃ d ∈ D, entry_sat_l(q,d,π)⟫
    obtain ⟨pb, pn⟩ := gen.proper p hp
    have cc := (proj.maps p c pb pn pc).1
    have pull : Dense_d M B R z (fun q => M.mem q U) p := by
      intro t tp
      obtain ⟨v, tv⟩ := proj.total t tp.1 tp.2.1
      have vc := proj.mono p c pb pn pc t v tp tv
      have va := proj.small.trans v c a vc.1 cc ac vc.2.2 ca
      obtain ⟨d, dv, hd⟩ := dense v ⟨vc.1, vc.2.1, va⟩
      obtain ⟨q, qt, qd⟩ := proj.lift t v tp.1 tp.2.1 tv d dv
      exact ⟨q, qt, (read q).mpr ⟨qt.1, d, hd, qd⟩⟩
    obtain ⟨q, hq, inU⟩ := gen.meets p hp U pull
    obtain ⟨_, d, hd, qd⟩ := (read q).mp inU
    exact ⟨d, proj.member gen hq qd, hd⟩

/-- If every full generic containing p sees an earlier-stage decision,
the restriction of p already forces it. Lift any contrary strengthening. -/
theorem reflect (zf : M.Models ZF) (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {p a} (pb : M.mem p B) (pn : p ≠ z) (pa : Entry_d M p a π)
    {P : M.Domain → Prop} (regular : Regular_d M C S w P)
    (sees : ∀ G, Generic_d M B R z G → G p → ∃ c, Projected M π C S G c ∧ P c) : P a := by
  obtain ⟨ac, an⟩ := proj.maps p a pb pn pa
  obtain ⟨enum, onto⟩ := count
  apply regular.2 a ac an
  intro d da
  obtain ⟨q, qp, qd⟩ := proj.lift p a pb pn pa d da
  obtain ⟨G, gen, hq⟩ := internal_generic_l proj.big enum onto qp.1 qp.2.1
  have small := proj.generic zf gen
  obtain ⟨c, hc, decision⟩ := sees G gen (gen.upward q p hq pb qp.2.2)
  obtain ⟨v, hv, vd, vc⟩ := small.directed d c (proj.member gen hq qd) hc
  obtain ⟨vC, vn⟩ := small.proper v hv
  exact ⟨v, ⟨vC, vn, vd⟩, regular.1 c v (small.proper c hc).1 ⟨vC, vn, vc⟩ decision⟩

/-- Apply reflection to the statement that the earlier map name σ takes
input x to k. The hypothesis reads σ in each projected generic. -/
theorem entry (zf : M.Models ZF) (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {p a b σ x k} (pb : M.mem p B) (pn : p ≠ z) (pa : Entry_d M p a π)
    (bc : M.mem b C) (ab : Entry_d M a b S) (name : Name_d M C σ)
    (sees : ∀ G, Generic_d M B R z G → G p →
      let H := Projected M π C S G
      ∀ X K f, Gval_d M C S w H x X → Gval_d M C S w H k K → Qval_d M C S w H σ f →
        Entry_d (extension_l M zf C S w H) X K f) :
    Nentry_d C S w b σ x k a := by
  obtain ⟨s, cs, ns, _⟩ := zf_check_l M zf bc x
  obtain ⟨t, ct, nt, _⟩ := zf_check_l M zf bc k
  refine ⟨s, t, cs, ct, proj.reflect zf count pb pn pa
    (rel_force_regular_l proj.small zf name ns nt) ?_⟩
  intro G gen hp
  let H := Projected M π C S G
  have hb : H b := ⟨bc, p, hp, a, pa, ab⟩
  obtain ⟨X, sx⟩ := name_value_l (R := S) (z := w) (U := H) ns
  obtain ⟨K, tk⟩ := name_value_l (R := S) (z := w) (U := H) nt
  obtain ⟨f, val⟩ := name_value_l (R := S) (z := w) (U := H) name
  exact (rel_force_truth_l proj.small zf (proj.generic zf gen) sx tk val).mpr
    (sees G gen hp X K f ⟨b, s, hb, cs, sx⟩ ⟨b, t, hb, ct, tk⟩ val)

/-- The semantic requirement on the lift τ of an earlier map name σ.
Only the entries at ground arguments are used. -/
def Lifts (zf : M.Models ZF) (B R z C S w π τ σ : M.Domain) : Prop :=
  ∀ G, Generic_d M B R z G →
    let H := Projected M π C S G
    ∀ g f, Qval_d M B R z G τ g → Qval_d M C S w H σ f →
    ∀ x k X K X' K', Gval_d M B R z G x X → Gval_d M B R z G k K →
      Gval_d M C S w H x X' → Gval_d M C S w H k K' →
      Entry_d (extension_l M zf B R z G) X K g →
      Entry_d (extension_l M zf C S w H) X' K' f

/-- Lemma 4 for entries of an earlier function name, with the check bases
chosen above the respective deciding conditions. -/
theorem restrict_decision (zf : M.Models ZF) (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {p a b c τ σ x k} (pb : M.mem b B) (hp : Below_d M B R z p b) (pa : Entry_d M p a π)
    (cc : M.mem c C) (ac : Entry_d M a c S) (nt : Name_d M B τ) (ns : Name_d M C σ)
    (lifted : Lifts zf B R z C S w π τ σ) (decided : Nentry_d B R z b τ x k p) :
    Nentry_d C S w c σ x k a := by
  apply proj.entry zf count hp.1 hp.2.1 pa cc ac ns
  intro G gen accepted H X' K' f hx' hk' vf
  have hb := gen.upward p b accepted pb hp.2.2
  obtain ⟨s, t, xs, kt, force⟩ := decided
  obtain ⟨X, vx⟩ := name_value_l (R := R) (z := z) (U := G)
    (check_name_l M (check_range_l M zf) pb xs)
  obtain ⟨K, vk⟩ := name_value_l (R := R) (z := z) (U := G)
    (check_name_l M (check_range_l M zf) pb kt)
  obtain ⟨g, vg⟩ := name_value_l (R := R) (z := z) (U := G) nt
  exact lifted G gen g f vg vf x k X K X' K' ⟨b, s, hb, xs, vx⟩ ⟨b, t, hb, kt, vk⟩
    hx' hk' ((rel_force_truth_l proj.big zf gen vx vk vg).mp ⟨p, accepted, force⟩)

end Projection
end Erdos739.Forcing
