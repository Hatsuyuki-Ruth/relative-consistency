module

public import Erdos739.Chromatic

@[expose] public section

/-! # Reading the closed sentences in an arbitrary ZFC model -/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}}

noncomputable def pairs (Z : M.Models ZFC) : kpair_convention_l.Interpretation M :=
  kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))

/-- Each edge of the subgraph must be an edge of the original graph.
The converse need not hold, even for two retained vertices. -/
theorem subgraph_iff {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (V E W D : M.Domain) :
    Subgraph I V E W D ↔ M.MemberSubset W V ∧ Graph I W D ∧
      ∀ x y, M.PairMember I x y D → M.PairMember I x y E := by
  constructor
  · rintro ⟨sub, edge, graph⟩
    exact ⟨sub, graph, fun _ _ ⟨p, code, hp⟩ => ⟨p, code, edge p hp⟩⟩
  · rintro ⟨sub, graph, adj⟩
    refine ⟨sub, ?_, graph⟩
    intro p hp
    obtain ⟨x, y, code⟩ := graph.1 p hp
    obtain ⟨q, hq, mem⟩ := adj x y ⟨p, code, hp⟩
    exact I.unique code hq ▸ mem

/-- Direct counterpart of the catalogue statement in one model.
For initial ordinals, membership expresses strict cardinal inequality. -/
def GraphAssertion (Z : M.Models ZFC) : Prop :=
  ∀ (V E : M.Domain) (g : Graph (pairs Z) V E) (ω κ : M.Domain),
    M.IsOmega ω → M.IsInfiniteCardinal (pairs Z) ω κ → M.mem κ (chromatic Z g) →
      ∃ (W D : M.Domain) (h : Subgraph (pairs Z) V E W D), chromatic Z h.2.2 = κ

/-- One graph omits an infinite cardinal strictly below its chromatic cardinal. -/
def HasCounterexample (Z : M.Models ZFC) : Prop :=
  ∃ (V E : M.Domain) (g : Graph (pairs Z) V E) (ω κ : M.Domain),
    M.IsOmega ω ∧ M.IsInfiniteCardinal (pairs Z) ω κ ∧ M.mem κ (chromatic Z g) ∧
      ∀ (W D : M.Domain) (h : Subgraph (pairs Z) V E W D), chromatic Z h.2.2 ≠ κ

theorem galvinIn_iff (Z : M.Models ZFC) :
    GalvinIn (pairs Z) ↔ GraphAssertion Z := by
  constructor
  · intro h V E g ω κ hw hk lt
    obtain ⟨W, D, sub, he⟩ := h V E ω κ g hw hk ((lt_chromatic_iff Z g hk.1).mp lt)
    exact ⟨W, D, sub, (chromatic_eq_iff Z sub.2.2 hk.1).mpr he⟩
  · intro h V E ω κ g hw hk nc
    obtain ⟨W, D, sub, eq⟩ := h V E g ω κ hw hk ((lt_chromatic_iff Z g hk.1).mpr nc)
    exact ⟨W, D, sub, (chromatic_eq_iff Z sub.2.2 hk.1).mp eq⟩

theorem satisfies_galvin_iff (Z : M.Models ZFC) :
    M.SatisfiesSentence Galvin ↔ GraphAssertion Z := by
  rw [Structure.satisfiesSentence_iff, ← galvinIn_iff]
  obtain ⟨a⟩ := M.nonempty
  exact ⟨fun h => (galvin_sat_l (pairs Z) Z.1 ⟨Fin.elim0, fun _ => a⟩).mp (h _),
    fun h f => (galvin_sat_l (pairs Z) Z.1 ⟨Fin.elim0, f⟩).mpr h⟩

theorem satisfies_notGalvin_iff (Z : M.Models ZFC) :
    M.SatisfiesSentence NotGalvin ↔ ¬ M.SatisfiesSentence Galvin := by
  rw [satisfies_galvin_iff Z, ← galvinIn_iff, Structure.satisfiesSentence_iff]
  obtain ⟨a⟩ := M.nonempty
  have read (f : FreeVarId → M.Domain) :
      Formula.satisfies (⟨Fin.elim0, f⟩ : Env M 0) NotGalvin.formula ↔ ¬ GalvinIn (pairs Z) :=
    (Formula.satisfies_neg_iff _ Galvin.formula).trans
      (not_congr (galvin_sat_l (pairs Z) Z.1 ⟨Fin.elim0, f⟩))
  exact ⟨fun h => (read (fun _ => a)).mp (h _), fun h f => (read f).mpr h⟩

theorem counterexample_iff (Z : M.Models ZFC) :
    M.SatisfiesSentence NotGalvin ↔ HasCounterexample Z := by
  rw [satisfies_notGalvin_iff Z, satisfies_galvin_iff Z]
  simp only [GraphAssertion, HasCounterexample, Classical.not_forall, not_exists, exists_prop, ne_eq]

theorem satisfies_gch_iff (Z : M.Models ZFC) :
    M.SatisfiesSentence (gch_sentence_l kpair_convention_l) ↔ GCH_d (pairs Z) := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨a⟩ := M.nonempty
  exact ⟨fun h => (gch_sat_l (pairs Z) Z.1 ⟨Fin.elim0, fun _ => a⟩).mp (h _),
    fun h f => (gch_sat_l (pairs Z) Z.1 ⟨Fin.elim0, f⟩).mpr h⟩

/-- GCH holds and Galvin's assertion fails in the same structure. -/
theorem counterTheory_iff :
    M.Models CounterTheory ↔ ∃ Z : M.Models ZFC, GCH_d (pairs Z) ∧ HasCounterexample Z := by
  constructor
  · intro h
    have Z : M.Models ZFC := ⟨h.1, fun t ht => h.2 t (Or.inl (Or.inl ht))⟩
    exact ⟨Z, (satisfies_gch_iff Z).mp (h.2 _ (Or.inl (Or.inr rfl))),
      (counterexample_iff Z).mp (h.2 _ (Or.inr rfl))⟩
  · rintro ⟨Z, gch, witness⟩
    refine ⟨Z.1, fun t ht => ?_⟩
    rcases ht with (ht | rfl) | rfl
    · exact Z.2 t ht
    · exact (satisfies_gch_iff Z).mpr gch
    · exact (counterexample_iff Z).mpr witness

end Erdos739
