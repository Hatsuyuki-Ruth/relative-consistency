module

public import Erdos739.PrepRead

@[expose] public section

/-! # Lemma 2(i) in the quotient model, and the generic guesses -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing
variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop}
  (r : Run M B R z G) (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (params : Parameters (pairs r.zfc) ω θ L E)

/-- The two functions extracted from the specific generic have a common
source. Keeping the union witnesses lets later arguments use any accepted
condition to determine entries in either function. -/
structure Tables (r : Run M B R z G) (θ L E : M.Domain) (T H : r.N.Domain) : Prop where
  source : ∃ F D, UnionState (Lifted r) ⟨r.j θ,r.j L,F,r.j θ,D⟩ ∧
    ProfileRows (pairs r.extZ) F T (r.j L) (r.j θ) (r.j E) ∧ GuessRows (pairs r.extZ) D H (r.j θ)

include O params in
theorem tables_exist : ∃ T H, Tables r θ L E T H := by
  obtain ⟨F,D,un⟩ := generic_union r O params
  have ok := lifted_valid r O
  have dir := lifted_directed r O
  have Z := ZFC.models_zf_l r.extZ
  obtain ⟨T, rows⟩ := (un.rectangle dir ok).asRows Z (pairs r.extZ)
  obtain ⟨H, guesses⟩ := (un.triangle dir ok).asRows Z (pairs r.extZ)
  exact ⟨T, H, ⟨F, D, un, rows, guesses⟩⟩

namespace Tables
variable {r} {T H : r.N.Domain} (tables : Tables r θ L E T H)

include tables

theorem rows : Rows (pairs r.extZ) T (r.j L) (r.j θ) (r.j E) := by
  obtain ⟨_,_,_,prof,_⟩ := tables.source
  exact prof.rows

theorem guesses : r.N.IsSetFunction (pairs r.extZ) H ∧ r.N.IsDomainOf (pairs r.extZ) (r.j θ) H ∧
    ∀ i w, r.N.PairMember (pairs r.extZ) i w H → r.N.IsSetFunctionFromTo (pairs r.extZ) w i i := by
  obtain ⟨_,_,_,_,guess⟩ := tables.source
  exact ⟨guess.fn, guess.dom, fun i w h => (guess.read i w h).1⟩

theorem row_entry {p : State M} (cp : Chosen G p) {a j c} (ac : Cell p.rows a j c)
    {f} (af : r.N.PairMember (pairs r.extZ) (r.j a) f T) :
    r.N.PairMember (pairs r.extZ) (r.j j) (r.j c) f := by
  obtain ⟨_,_,un,prof,_⟩ := tables.source
  exact ((prof.read _ _ af).2 _ _).mpr (un.rows.cell.mpr ⟨_, ⟨p,cp,rfl⟩, up_cell r ac⟩)

theorem guess_entry {p : State M} (cp : Chosen G p) {i j c} (ic : Cell p.guesses i j c)
    {w} (iw : r.N.PairMember (pairs r.extZ) (r.j i) w H) :
    r.N.PairMember (pairs r.extZ) (r.j j) (r.j c) w := by
  obtain ⟨_,_,un,_,guess⟩ := tables.source
  exact ((guess.read _ _ iw).2 _ _).mpr (un.guesses.cell.mpr ⟨_, ⟨p,cp,rfl⟩, up_cell r ic⟩)

variable (ord : ProductOrder (pairs r.zfc) ω θ L E B R z)
include ord

theorem differ {p : State M} (cp : Chosen G p) {a b f g}
    (ha : M.mem a p.support) (hb : M.mem b p.support) (ne : a ≠ b)
    (af : r.N.PairMember (pairs r.extZ) (r.j a) f T)
    (bg : r.N.PairMember (pairs r.extZ) (r.j b) g T) :
    ¬ AgreeAt (pairs r.extZ) f g (r.j p.height) := by
  obtain ⟨_,_,un,prof,_⟩ := tables.source
  have lower := un.lower (lifted_directed r ord) (lifted_valid r ord) (p := p.up r) ⟨p,cp,rfl⟩
  exact prof.differ (ZFC.models_zf_l r.extZ) af bg (fun h => ne (r.inj h))
    (r.mem.mpr (chosen_valid r ord p cp).1) (r.mem.mpr ha) (r.mem.mpr hb) lower.2.2.2.2.2

/-- If the distinguished rows of two merged conditions coincide, their
first split occurs exactly at the common height. -/
theorem split_at_height {p : State M} (cp : Chosen G p) {a b f g}
    (ha : M.mem a p.support) (hb : M.mem b p.support) (ne : a ≠ b)
    (eq : ∀ j c, Cell p.rows a j c → Cell p.rows b j c)
    (af : r.N.PairMember (pairs r.extZ) (r.j a) f T)
    (bg : r.N.PairMember (pairs r.extZ) (r.j b) g T) :
    FirstSplit (pairs r.extZ) f g (r.j p.height) := by
  refine ⟨?_, tables.differ ord cp ha hb ne af bg⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := (r.full p.height i).mp hi
  obtain ⟨c,ac⟩ := (chosen_valid r ord p cp).rect.2.1 a ha j hj
  exact AgreeAt.of_common (tables.rows.row af) (tables.rows.row bg)
    (tables.row_entry cp ac af) (tables.row_entry cp (eq j c ac) bg)

/-- The old λ is used as a set of indices. This argument does not yet
need it to remain a cardinal. -/
theorem lemmaTwo_i (data : Parameters (pairs r.zfc) ω θ L E) :
    Rows (pairs r.extZ) T (r.j L) (r.j θ) (r.j E) ∧
    ∀ a b f g, r.N.PairMember (pairs r.extZ) a f T → r.N.PairMember (pairs r.extZ) b g T →
      (a ≠ b → ∃ d, r.N.mem d (r.j θ) ∧ FirstSplit (pairs r.extZ) f g d) ∧
      (∀ j, r.N.mem j (r.j θ) → AgreeAt (pairs r.extZ) f g j → AgreeBelow (pairs r.extZ) f g j) := by
  obtain ⟨_,_,un,prof,_⟩ := tables.source
  have rect := un.rectangle (lifted_directed r ord) (lifted_valid r ord)
  refine ⟨prof.rows, fun x y f g xf yg => ⟨?_, fun _ => prof.coherent rect.2.2.2 xf yg⟩⟩
  intro ne
  obtain ⟨a,ha,rfl⟩ := (r.full L x).mp ((prof.rows.2.1 x).mpr ⟨f, xf⟩)
  obtain ⟨b,hb,rfl⟩ := (r.full L y).mp ((prof.rows.2.1 y).mpr ⟨g, yg⟩)
  obtain ⟨p,cp,ap⟩ := chosen_index r ord data ha
  obtain ⟨q,cq,bq⟩ := chosen_index r ord data hb
  obtain ⟨s,cs,sp,sq⟩ := chosen_directed r ord p cp q cq
  have diff := tables.differ ord cs (sp.2.1 a ap) (sq.2.1 b bq) (fun h => ne (congrArg r.j h)) xf yg
  exact first_split (ZFC.models_zf_l r.extZ) (preservation r ord data).omegaOne.1
    (r.mem.mpr (chosen_valid r ord s cs).1) diff

end Tables
end Erdos739.Prep
