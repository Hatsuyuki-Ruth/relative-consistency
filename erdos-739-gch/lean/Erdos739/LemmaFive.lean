module

public import Erdos739.DirectGCH
public import Erdos739.FusionRecursion

@[expose] public section

/-! # Lemma 5. Distributivity, the chain condition and preservation -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ : M.Domain}

/-- The θ-row version suffices because smaller dense families can be reindexed. -/
def DenseIntersection : Prop :=
  ∀ M : Structure.{0}, ∀ Z : M.Models ZFC, ∀ d : Setup M, d.Valid Z →
    ∀ H α B R, M.IsOrdinal α → Stage (pairs Z) d H α B R → Distributive_d (M := M) B R d.z d.θ

theorem denseIntersection : DenseIntersection :=
  fun _ _ _ ok _ _ _ _ _ O => Fusion.distributive O ok

/-- Combine distributivity with the chain condition and preservation theorems. -/
theorem lemmaFive_of_distributive (ok : d.Valid Z)
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L) (tower : Tower Z d Λ H)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) (slot : AtStage H α B R)
    (dist : Distributive_d (M := M) B R d.z d.θ) :
    (∀ β, M.mem β d.L → Distributive_d (M := M) B R d.z β) ∧
    Ccc_d M (pairs Z) d.L B R d.z ∧
    ∀ G, ∀ run : Run M B R d.z G,
      run.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧
      (∀ κ, M.IsCardinal (pairs Z) κ → run.N.IsCardinal (pairs run.extZ) (run.j κ)) ∧
      (∀ κ δ, M.IsCofinality (pairs Z) κ δ →
        run.N.IsCofinality (pairs run.extZ) (run.j κ) (run.j δ)) := by
  exact ⟨fun β bl => distributive_of_injection (tower.sound slot).order dist
      ((ok.params.lambda.2 β (ok.params.lambda.1.mem bl)).mp bl),
    tower.chain_condition ok hart gch slot,fun _ run =>
      preservation run ok hart gch dist tower slot rfl⟩

/-- Lemma 5 at any stage of the tower. Under GCH, the direct order
is <λ-distributive and Λ-cc and preserves cardinals, cofinalities and GCH. -/
theorem lemmaFive (ok : d.Valid Z)
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L) (tower : Tower Z d Λ H)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) (slot : AtStage H α B R) :
    (∀ β, M.mem β d.L → Distributive_d (M := M) B R d.z β) ∧
    Ccc_d M (pairs Z) d.L B R d.z ∧
    ∀ G, ∀ run : Run M B R d.z G,
      run.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧
      (∀ κ, M.IsCardinal (pairs Z) κ → run.N.IsCardinal (pairs run.extZ) (run.j κ)) ∧
      (∀ κ δ, M.IsCofinality (pairs Z) κ δ →
        run.N.IsCofinality (pairs run.extZ) (run.j κ) (run.j δ)) := by
  exact lemmaFive_of_distributive ok hart tower gch slot
    (Fusion.distributive (tower.sound slot) ok)

end Erdos739.Direct
