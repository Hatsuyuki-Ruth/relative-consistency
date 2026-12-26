module

public import Erdos739.JointChoices
public import Erdos739.FinalOrder

@[expose] public section

/-! # Data for the final colour decision in §7

A completed branch specifies the graph and table through y. The
answers for earlier names use the common check base. We have yet to
decide h(y). Each selected extension records the earlier
colour decision made at its step. -/

namespace Erdos739.Direct
open Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}
variable {Λ ρ W₀ : M.Domain}

/-- The two presentations in the library differ only in the order of
the two checked arguments and their existential quantifiers. -/
theorem entry_iff_value :
    Nentry_d B R z b τ x k p ↔ Old_value_d M B R z b τ p x k := by
  constructor
  · rintro ⟨s,t,cs,ct,h⟩
    exact ⟨s,cs,t,ct,h⟩
  · rintro ⟨s,cs,t,ct,h⟩
    exact ⟨s,t,cs,ct,h⟩

theorem keep_entry (O : Cond_order_d M B R z) (zf : M.Models ZF) (bb : M.mem b B)
    (name : Name_d M B τ) (pb : M.mem p B) (vp : Below_d M B R z v p)
    (value : Nentry_d B R z b τ x k p) : Nentry_d B R z b τ x k v :=
  entry_iff_value.mpr (old_value_lower_l O zf bb name p v pb vp (entry_iff_value.mp value))

theorem change_base (O : Cond_order_d M B R z) (zf : M.Models ZF)
    (bb : M.mem b B) (cb : M.mem c B) (pb : Below_d M B R z p b)
    (pc : Below_d M B R z p c) (name : Name_d M B τ) (value : Nentry_d B R z b τ x k p) :
    Nentry_d B R z c τ x k p :=
  entry_of_equal zf O bb cb pb pc name name (eq_force_refl_l O zf pb.1 name) value

/-- All earlier names are still names in the larger order. -/
theorem Listed.name (names : Listed Z setup Λ H) (tower : Tower Z setup Λ H)
    (O : Stage (pairs Z) setup H α B R) (oa : M.IsOrdinal α) (le : M.MemberSubset α Λ)
    (xa : M.mem ξ α) (e : Entry_d M ξ σ setup.N) : Name_d M B σ := by
  obtain ⟨C,S,slot,V⟩ := tower.has ξ (.inr (le ξ xa))
  obtain ⟨_,_,_,_,fn⟩ := names.2 ξ σ e C S slot
  exact O.name_inclusion V (oa.transitive ξ xa) fn.2.2.1

/-- The entries of (11) on the permanently labelled columns, and the
decisions made in stage order for the corresponding earlier names. -/
def AtVertex (setup : Setup M)
    (B R π y f u p : M.Domain) (q : State M) : Prop :=
  ∀ ξ j, Entry_d M ξ j π →
    (∀ c, Entry_d M j c f → ∃ F, Entry_d M ξ F q.table ∧ Entry_d M y c F) ∧
    ∀ σ k, Entry_d M ξ σ setup.N → Entry_d M j k u →
      Nentry_d B R setup.z setup.b σ y k p

/-- Each scheduled positive request supplies an earlier neighbour,
and the branch extends the condition that decided its colour. -/
def SelectedEdges (Z : M.Models ZFC) (setup : Setup M)
    (B R b τ P tags J D y f u p : M.Domain) (q : State M) : Prop :=
  ∀ r : Request M, r.Valid (pairs Z) P setup.L setup.θ → r.Eligible (pairs Z) f u →
    ∀ m, M.mem m setup.θ → r.Tagged (pairs Z) tags m →
      ∀ i, M.mem i setup.θ → M.mem r.d i → Scheduled (pairs Z) J D i f u m →
        ∃ t e, Entry_d M t y q.graph.graph ∧ M.mem e B ∧ Below_d M B R setup.z p e ∧
          Nentry_d B R setup.z b τ t r.k e

/-- A single y works for all profiles. There is no compatibility
requirement on conditions chosen for different profiles. -/
def Branches (Z : M.Models ZFC) (setup : Setup M)
    (B R b τ P π tags J D root γ y : M.Domain) : Prop :=
  ∀ a, M.mem a setup.L → ∀ f, Entry_d M a f P →
    ∃ u p, ∃ q : State M, M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ ∧
      Below_d M B R setup.z p root ∧ q.Code p ∧ Entry_d M y γ q.graph.labels ∧
      AtVertex setup B R π y f u p q ∧ SelectedEdges Z setup B R b τ P tags J D y f u p q

end Erdos739.Direct
