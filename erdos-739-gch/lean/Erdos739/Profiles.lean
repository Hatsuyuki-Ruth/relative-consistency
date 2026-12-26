module

public import Erdos739.DoubleSuccessor
public import YesMetaZFC.SetTheory.Ideal.Club

@[expose] public section

/-!
# The preparation required in Lemma 2

The profiles, all assignments to them and the diamond guesses are sets in
the prepared model. A host-language choice function on the domain of a
countable model cannot be substituted for an internal assignment here.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

set_predicate Rows / rows_m[𝒞] (Z L θ E) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(Z) ∧ Formula.satisfies_isDomain_iff(L,Z) ∧
    ∀ a f, pairIn(a,f,Z) → functionFromTo(f,θ,E)⟫

/-- Pointwise comparison, useful also for initial segments with different domains. -/
set_predicate AgreeAt / agreeAt_m[𝒞] (f g j) in M using I :=
  ⟪∀ c, pairIn(j,c,f) ↔ pairIn(j,c,g)⟫

set_predicate AgreeBelow / agreeBelow_m[𝒞] (f g d) in M using I :=
  ⟪∀ j ∈ d, AgreeAt(f,g,j)⟫

set_predicate FirstSplit / firstSplit_m[𝒞] (f g d) in M using I :=
  ⟪AgreeBelow(f,g,d) ∧ ¬ AgreeAt(f,g,d)⟫

/-- Lemma 2(ii), including the common final colour and agreement only
strictly below the first split. -/
set_predicate Matching / matching_m[𝒞] (Z L θ) in M using I :=
  ⟪∀ K U, functionFromTo(K,L,θ) → Rows(U,L,θ,θ) →
    ∃ a ∈ L, ∃ b ∈ L, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
      ∃ f g u v k, pairIn(a,f,Z) ∧ pairIn(b,g,Z) ∧ pairIn(a,u,U) ∧ pairIn(b,v,U) ∧
        pairIn(a,k,K) ∧ pairIn(b,k,K) ∧
          ∃ d ∈ θ, FirstSplit(f,g,d) ∧ AgreeBelow(u,v,d)⟫

set_predicate Profiles / profiles_m[𝒞] (Z L θ E) in M using I :=
  ⟪Rows(Z,L,θ,E) ∧
    (∀ a b f g, pairIn(a,f,Z) → pairIn(b,g,Z) →
      (¬ Formula.satisfies_extensionalEq_iff_eq(a,b) → ∃ d ∈ θ, FirstSplit(f,g,d)) ∧
      (∀ j ∈ θ, AgreeAt(f,g,j) → AgreeBelow(f,g,j))) ∧ Matching(Z,L,θ)⟫

/-- Functional diamond, stated by meeting each internal club of θ. -/
set_predicate FunctionalDiamond / functionalDiamond_m[𝒞] (H θ) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ Formula.satisfies_isDomain_iff(θ,H) ∧
    (∀ i w, pairIn(i,w,H) → functionFromTo(w,i,i)) ∧
    ∀ f, functionFromTo(f,θ,θ) → ∀ C, Oc_club_d(θ,C) →
      ∃ i ∈ C, ∃ w, pairIn(i,w,H) ∧ Formula.satisfies_isRestriction_iff(w,f,i)⟫

set_predicate PreparedIn / prepared_m[𝒞] () bound in M using I :=
  ⟪∃ ω θ L E Z H, isOmega(ω) ∧ Hartogs_d(θ,ω) ∧ Hartogs_d(L,θ) ∧
    (∀ n, n ∈ E ↔ n ∈ ω ∧ ∃ m ∈ ω, Formula.satisfies_isOrdinalAddition_iff(n,m,m)) ∧
    Profiles(Z,L,θ,E) ∧ FunctionalDiamond(H,θ)⟫

end

noncomputable def Preparation : Sentence :=
  ⟨prepared_m kpair_convention_l, prepared_m_freeClosed kpair_convention_l⟩

def Prepared (M : Structure.{u}) : Prop := M.SatisfiesSentence Preparation

theorem prepared_iff (Z : M.Models ZFC) : Prepared M ↔ PreparedIn (pairs Z) := by
  unfold Prepared
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨a⟩ := M.nonempty
  exact ⟨fun h => (prepared_sat_l (pairs Z) Z.1 ⟨Fin.elim0, fun _ => a⟩).mp (h _),
    fun h f => (prepared_sat_l (pairs Z) Z.1 ⟨Fin.elim0, f⟩).mpr h⟩

variable {I : 𝒞.Interpretation M} {H Z L θ E f g a b d j : M.Domain}

theorem Rows.row (rows : Rows I Z L θ E) (af : M.PairMember I a f Z) :
    M.IsSetFunctionFromTo I f θ E := rows.2.2 a f af

theorem AgreeAt.of_common {c} (hf : M.IsSetFunctionFromTo I f θ E)
    (hg : M.IsSetFunctionFromTo I g θ E)
    (fc : M.PairMember I j c f) (gc : M.PairMember I j c g) : AgreeAt I f g j := by
  intro k
  exact ⟨fun fk => (hf.1.2 j c k fc fk) ▸ gc, fun gk => (hg.1.2 j c k gc gk) ▸ fc⟩

/-- In a copied column, an equal profile entry must be before the split.
The label j is independent of the index of the forcing stage. -/
theorem Profiles.before_split (ext : Extensional M) (o : M.IsOrdinal θ)
    (profiles : Profiles I Z L θ E) (af : M.PairMember I a f Z) (bg : M.PairMember I b g Z)
    (dt : M.mem d θ) (diff : ¬ AgreeAt I f g d)
    {c} (fc : M.PairMember I j c f) (gc : M.PairMember I j c g) : M.mem j d := by
  have hf := Rows.row profiles.1 af
  have jt := hf.input_mem_of_pairMember fc
  have eq := AgreeAt.of_common hf (Rows.row profiles.1 bg) fc gc
  rcases o.compare_eq_l ext jt dt with same | lt | gt
  · exact (diff (same ▸ eq)).elim
  · exact lt
  · exact (diff ((profiles.2.1 a b f g af bg).2 j jt eq d gt)).elim

/-- Any coded history and request can be guessed after its split. -/
theorem FunctionalDiamond.after (zf : M.Models ZF) (lim : M.IsLimitOrdinal θ)
    (diamond : FunctionalDiamond I H θ) (dt : M.mem d θ)
    (hf : M.IsSetFunctionFromTo I f θ θ) :
    ∃ i, M.mem i θ ∧ M.mem d i ∧
      ∃ w, M.PairMember I i w H ∧ M.IsRestrictionOf I w f i := by
  obtain ⟨C, club, tail⟩ := oc_tail_club_l (ZF.modelsKP zf) lim dt
  obtain ⟨i, ic, guess⟩ := diamond.2.2.2 f hf C club
  obtain ⟨it, di⟩ := (tail i).mp ic
  exact ⟨i, it, di, guess⟩

end Erdos739
