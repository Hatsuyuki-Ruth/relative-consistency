module

public import Erdos739
public import PalomarStatement

@[expose] public section

/-!
# Connecting the standalone statement to the syntactic consistency theorem

We translate the first-order axiom schemes between the two languages.
Soundness and completeness then identify model existence with consistency on
each side of the implication. The last theorem applies the original proof.
-/

namespace Erdos739.Palomar
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

namespace Bridge

def view (A : Structure.{0}) : World := ⟨A.Domain, A.nonempty, A.mem⟩

def unpack (M : World) : Structure.{0} := ⟨M.D, M.nonempty, M.mem⟩

variable {A : Structure.{0}}

/-- Read each YesMetaZFC schema as a formula of the standalone language. -/
def read {n : Nat} (p : Definitional.ClosedFormula coreSignature 1 n) : Form n :=
  match p with
  | .falsum => .bot
  | .truth => .top
  | .mem i j => .mem i j
  | .atom .extensionalEq _ v => .same (v.get 0) (v.get 1)
  | .atom .subset _ v => .sub (v.get 0) (v.get 1)
  | .neg p => .neg (read p)
  | .conj p q => .conj (read p) (read q)
  | .disj p q => .disj (read p) (read q)
  | .imp p q => .imp (read p) (read q)
  | .iff p q => .iff (read p) (read q)
  | .forallE p => .all (read p)
  | .existsE p => .ex (read p)

/-- Every standalone formula is represented by a YesMetaZFC schema. -/
def encode {n : Nat} (p : Form n) : Definitional.ClosedFormula coreSignature 1 n :=
  match p with
  | .bot => .falsum
  | .top => .truth
  | .mem i j => .mem i j
  | .same i j => .atom .extensionalEq (by decide) #v[i, j]
  | .sub i j => .atom .subset (by decide) #v[i, j]
  | .neg p => .neg (encode p)
  | .conj p q => .conj (encode p) (encode q)
  | .disj p q => .disj (encode p) (encode q)
  | .imp p q => .imp (encode p) (encode q)
  | .iff p q => .iff (encode p) (encode q)
  | .all p => .forallE (encode p)
  | .ex p => .existsE (encode p)

theorem read_encode {n : Nat} (p : Form n) : read (encode p) = p := by
  induction p <;> simp only [read, encode, *] <;> rfl

theorem read_iff {n : Nat} (p : Definitional.ClosedFormula coreSignature 1 n)
    (a : Fin n → A.Domain) :
    (view A).Holds (read p) a ↔ Definitional.ClosedFormula.denote (M := A) p a := by
  induction p with
  | falsum | truth | mem => rfl
  | atom r _ v => cases r <;> rfl
  | neg _ ih => exact not_congr (ih a)
  | conj _ _ ih jh => exact and_congr (ih a) (jh a)
  | disj _ _ ih jh => exact or_congr (ih a) (jh a)
  | imp _ _ ih jh => exact imp_congr (ih a) (jh a)
  | iff _ _ ih jh => exact iff_congr (ih a) (jh a)
  | forallE _ ih => exact forall_congr' fun x => ih (push x a)
  | existsE _ ih => exact exists_congr fun x => ih (push x a)

theorem encode_iff {n : Nat} (p : Form n) (a : Fin n → A.Domain) :
    (view A).Holds p a ↔ Definitional.ClosedFormula.denote (M := A) (encode p) a := by
  rw [← read_iff, read_encode]

theorem choice_iff (ext : Extensional A) (f : FreeVarId → A.Domain) :
    Formula.satisfies (⟨Fin.elim0, f⟩ : Env A 0) Axioms.choice.formula ↔ (view A).Choice := by
  simp only [Axioms.choice, Sentence.ofFormula, Formula.satisfies_forall_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, Formula.extensionalNe, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq ext,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl

/-- The axioms in the Challenge characterize precisely the models of ZFC. -/
theorem zfc_iff (A : Structure.{0}) : (view A).IsZFC ↔ A.Models ZFC := by
  constructor
  · intro z
    have ext : Extensional A := ⟨z.ext⟩
    refine ⟨ext, fun s hs => ?_⟩
    rw [Structure.satisfiesSentence_iff]
    intro f
    cases hs with
    | choice => exact (choice_iff ext f).mpr z.choice
    | zf hs =>
      cases hs with
      | extensionality =>
        simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
          Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_extensionalEq_iff_eq ext]
        exact ext.eq_of_same_members
      | emptySet => exact (Axioms.satisfies_emptySet_iff f).mpr z.empty
      | pairing => exact (Axioms.satisfies_pairing_iff f).mpr z.pairing
      | union => exact (Axioms.satisfies_union_iff f).mpr z.union
      | powerSet => exact (Axioms.satisfies_powerSet_iff f).mpr z.power
      | infinity => exact (Axioms.satisfies_infinity_iff f).mpr z.infinity
      | foundation => exact (Axioms.foundation_sat_iff_d f).mpr z.foundation
      | separation φ =>
        apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr
        intro a
        apply (Axioms.Schema.separation_sat_iff_d _ φ).mpr
        intro X
        obtain ⟨Y, hY⟩ := z.separation (read φ.code) a X
        exact ⟨Y, fun x => (hY x).trans (and_congr Iff.rfl (read_iff (A := A) φ.code (push x a)))⟩
      | collection φ =>
        apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ)).mpr
        intro a
        apply (Axioms.Schema.collection_sat_iff_d _ φ).mpr
        intro X total
        have eq (x y : A.Domain) := read_iff (A := A) φ.code (push y (push x a))
        obtain ⟨Y, hY⟩ := z.collection (read φ.code) a X fun x hx =>
          (exists_congr (eq x)).mpr (total x hx)
        refine ⟨Y, fun x hx => ?_⟩
        obtain ⟨y, hy, h⟩ := hY x hx
        exact ⟨y, hy, (eq x y).mp h⟩
  · intro z
    obtain ⟨x₀⟩ := A.nonempty
    let f : FreeVarId → A.Domain := fun _ => x₀
    have h := ZFC.models_zf_l z
    refine {
      ext := z.1.eq_of_same_members
      empty := (Axioms.satisfies_emptySet_iff (ℳ := A) f).mp (h.2 _ .emptySet f)
      pairing := (Axioms.satisfies_pairing_iff (ℳ := A) f).mp (h.2 _ .pairing f)
      union := (Axioms.satisfies_union_iff (ℳ := A) f).mp (h.2 _ .union f)
      power := (Axioms.satisfies_powerSet_iff (ℳ := A) f).mp (h.2 _ .powerSet f)
      infinity := (Axioms.satisfies_infinity_iff (ℳ := A) f).mp (h.2 _ .infinity f)
      foundation := (Axioms.foundation_sat_iff_d (ℳ := A) f).mp (h.2 _ .foundation f)
      choice := (choice_iff z.1 f).mp (z.2 _ .choice f)
      separation := ?_
      collection := ?_ }
    · intro n p a X
      obtain ⟨Y, hY⟩ := ZF.separation_exists_d h (⟨encode p⟩ : UnarySchema n) ⟨a, f⟩ X
      exact ⟨Y, fun x => (hY x).trans (and_congr Iff.rfl (encode_iff (A := A) p (push x a)).symm)⟩
    · intro n p a X total
      have eq (x y : A.Domain) := encode_iff (A := A) p (push y (push x a))
      obtain ⟨Y, hY⟩ := ZF.collection_exists_d h (⟨encode p⟩ : BinarySchema n) ⟨a, f⟩ X
        fun x hx => (exists_congr (eq x)).mp (total x hx)
      refine ⟨Y, fun x hx => ?_⟩
      obtain ⟨y, hy, r⟩ := hY x hx
      exact ⟨y, hy, (eq x y).mpr r⟩

theorem ordinal_iff (o : A.Domain) : (view A).Ordinal o ↔ A.IsOrdinal o := by
  constructor
  · rintro ⟨t, i, s, c, l⟩
    exact ⟨t, ⟨⟨i, s, c⟩, l⟩⟩
  · intro h
    exact ⟨h.transitive, h.wellOrder.linear.irrefl, h.wellOrder.linear.trans,
      h.wellOrder.linear.compare, h.wellOrder.least⟩

theorem infinite_iff (z : A.Models ZFC) (w k : A.Domain) :
    (view A).InfiniteCardinal w k ↔ A.IsInfiniteCardinal (pairs z) w k :=
  and_congr (and_congr (ordinal_iff (A := A) k) Iff.rfl) Iff.rfl

theorem hartogs_iff (z : A.Models ZFC) (h k : A.Domain) :
    (view A).Hartogs h k ↔ A.IsHartogsNumber (pairs z) h k :=
  and_congr (ordinal_iff (A := A) h)
    (forall_congr' fun a => imp_congr (ordinal_iff (A := A) a) Iff.rfl)

theorem gch_iff (z : A.Models ZFC) : (view A).GCH ↔ GCH_d (pairs z) := by
  refine forall_congr' fun w => forall_congr' fun k =>
    forall_congr' fun P => forall_congr' fun h => ?_
  exact imp_congr Iff.rfl (imp_congr (infinite_iff z w k)
    (imp_congr Iff.rfl (imp_congr (hartogs_iff z h k) Iff.rfl)))

/-- Both graph definitions use the same internal Kuratowski pairs. -/
theorem galvin_iff (z : A.Models ZFC) : (view A).Galvin ↔ GalvinIn (pairs z) := by
  refine forall_congr' fun V => forall_congr' fun E =>
    forall_congr' fun w => forall_congr' fun k => ?_
  exact imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr (infinite_iff z w k) Iff.rfl))

theorem gap_iff (z : A.Models ZFC) : ¬ (view A).Galvin ↔ HasCounterexample z := by
  rw [← counterexample_iff z, satisfies_notGalvin_iff z, satisfies_galvin_iff z,
    ← galvinIn_iff z, galvin_iff z]

theorem counter_iff (A : Structure.{0}) :
    ((view A).IsZFC ∧ (view A).GCH ∧ ¬ (view A).Galvin) ↔ A.Models CounterTheory := by
  rw [counterTheory_iff]
  constructor
  · rintro ⟨h, g, ng⟩
    have z := (zfc_iff A).mp h
    exact ⟨z, (gch_iff z).mp g, (gap_iff z).mp ng⟩
  · rintro ⟨z, g, ng⟩
    exact ⟨(zfc_iff A).mpr z, (gch_iff z).mpr g, (gap_iff z).mpr ng⟩

theorem base_iff : (∃ M : World, M.IsZFC) ↔ Consistent ZFC := by
  constructor
  · rintro ⟨M, h⟩
    exact FirstOrderSemantics.consistent_l ((zfc_iff (unpack M)).mp h)
  · intro h
    obtain ⟨A, z, _⟩ := countable_model (.zf .extensionality) h
    exact ⟨view A, (zfc_iff A).mpr z⟩

theorem countermodel_iff :
    (∃ M : World, M.IsZFC ∧ M.GCH ∧ ¬ M.Galvin) ↔ Consistent CounterTheory := by
  constructor
  · rintro ⟨M, h⟩
    exact FirstOrderSemantics.consistent_l ((counter_iff (unpack M)).mp h)
  · intro h
    obtain ⟨A, z, _⟩ := countable_model (Or.inl (Or.inl (.zf .extensionality))) h
    exact ⟨view A, (counter_iff A).mpr z⟩

end Bridge

/-- Soundness and completeness apply separately to the premise and conclusion. -/
theorem relativeConsistency_iff :
    ((∃ M : World, M.IsZFC) → ∃ M : World, M.IsZFC ∧ M.GCH ∧ ¬ M.Galvin) ↔
      Erdos739.RelativeConsistency :=
  imp_congr Bridge.base_iff Bridge.countermodel_iff

/-- If ZFC has a model, it has a model satisfying GCH in which Galvin's assertion fails. -/
theorem relativeConsistency :
    (∃ M : World, M.IsZFC) → ∃ M : World, M.IsZFC ∧ M.GCH ∧ ¬ M.Galvin :=
  relativeConsistency_iff.mpr Erdos739.Direct.relativeConsistency

end Erdos739.Palomar
