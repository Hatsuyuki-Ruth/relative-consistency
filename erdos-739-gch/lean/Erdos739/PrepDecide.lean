module

public import Erdos739.PrepProfiles

@[expose] public section

/-!
# Deciding a countable restriction of a name

Take an internal injection of the requested domain into ω. At an unused
natural number the dense open requirement is vacuous. This works for
the empty domain, finite domains and arbitrary countable ordinals alike.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing YesMetaZFC.SetTheory.InnerModel

set_predicate Decides / decides_m (B R z b τ p d Y) in M :=
  ⟪∀ j ∈ d, ∃ y ∈ Y, old_value_sat_l(B,R,z,b,τ,p,j,y)⟫

set_predicate AtSlot / atSlot_m (B R z b τ Y f n p) in M :=
  ⟪∀ i, entry_sat_l(i,n,f) → ∃ y ∈ Y, old_value_sat_l(B,R,z,b,τ,p,i,y)⟫

/-- Both the name's typing and the check names are valid on this cone. -/
structure Certified (M : Structure.{u}) (B R z b a τ X Y : M.Domain) : Prop where
  base : M.mem b B
  below : Below_d M B R z a b
  typed : MapName M B R z X Y b a τ

variable {B R z b a τ X Y ω θ L E d p q : M.Domain}
  (O : Cond_order_d M B R z) (Z : M.Models ZF)

namespace Certified

theorem name (h : Certified M B R z b a τ X Y) : Name_d M B τ := by
  obtain ⟨_, _, _, _, fn⟩ := h.typed
  exact fn.2.2.1

include O Z

theorem restrict (typed : MapName M B R z X Y b p τ) (bb : M.mem b B) (pb : M.mem p B)
    (ab : Below_d M B R z a b) (ap : Below_d M B R z a p) :
    Certified M B R z b a τ X Y := by
  obtain ⟨s,t,cs,ct,hn⟩ := typed
  have names := fn_env_names_l hn.1 hn.2.1 hn.2.2.1
  exact ⟨bb, ab, s, t, cs, ct, hn.1, hn.2.1, hn.2.2.1,
    (forces_regular_l O Z fn_body_m _ names).1 p a pb ap hn.2.2.2⟩

variable (h : Certified M B R z b a τ X Y)
include h

theorem lower {i v} (pb : M.mem p B) (qp : Below_d M B R z q p)
    (hv : Old_value_d M B R z b τ p i v) : Old_value_d M B R z b τ q i v :=
  old_value_lower_l O Z h.base h.name p q pb qp hv

theorem unique {i v w} (pa : Below_d M B R z p a)
    (hv : Old_value_d M B R z b τ p i v) (hw : Old_value_d M B R z b τ p i w) : v = w := by
  obtain ⟨_, _, _, _, fn⟩ := h.typed
  exact old_value_unique_l O Z fn h.below.1 h.base pa (below_trans_l O h.base pa h.below) hv hw

theorem decide
    (dis : Distributive_d (M := M) B R z ω) (sub : M.MemberSubset d X)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) d ω) :
    Dense_d M B R z (fun p => Decides B R z b τ p d Y) a := by
  intro p pa
  obtain ⟨f,hf⟩ := count
  obtain ⟨s,t,cs,ct,fn⟩ := h.typed
  let ρ := ((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push τ).push Y).push f
  let φ : BinarySchema 7 :=
    {code := closedₛ (atSlot_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read i x : φ.denote ρ i x ↔ AtSlot B R z b τ Y f i x := readₛ atSlot_sat_l Z.1 ..
  have dense n (_ : M.mem n ω) : Dense_d M B R z (φ.denote ρ n) p := by
    intro x xp
    by_cases used : ∃ i, Entry_d M i n f
    · obtain ⟨i,hi⟩ := used
      have ix := sub i (hf.1.input_mem_of_pairMember hi)
      obtain ⟨y,yx,hy⟩ := old_value_dense_l O Z fn h.base h.below cs ct ix x
        (below_trans_l O h.below.1 xp pa)
      refine ⟨y, yx, (read n y).mpr (fun j hj => ?_)⟩
      exact hf.2 i j n hi hj ▸ hy
    · exact ⟨x, below_refl_l O xp.1 xp.2.1, (read n x).mpr (fun j hj => (used ⟨j,hj⟩).elim)⟩
  have lowerSlot n (_ : M.mem n ω) : Lower_d M B R z (φ.denote ρ n) := by
    intro x y xb yx hx
    apply (read n y).mpr
    intro i hi
    obtain ⟨v,hv,xv⟩ := (read n x).mp hx i hi
    exact ⟨v,hv,h.lower O Z xb yx xv⟩
  obtain ⟨q,qp,dec⟩ := distributive_intersection_l Z dis φ ρ dense lowerSlot pa.1 pa.2.1
  refine ⟨q,qp,fun i hi => ?_⟩
  obtain ⟨n,nw,hin⟩ := hf.1.2.2 i hi
  exact (read n q).mp (dec n nw) i hin

end Certified

end Erdos739.Prep
