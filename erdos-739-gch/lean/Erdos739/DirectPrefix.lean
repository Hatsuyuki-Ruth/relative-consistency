module

public import Erdos739.DirectMatrices

@[expose] public section

/-!
# Independence from future name choices

Bookkeeping chooses names using the order at the current stage. The
order at α is already determined by the choices strictly below α,
even when the remaining part of the sequence is still empty.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ Λ' C S F D δ : M.Domain}

/-- Replace the table parameter without changing the check base. -/
def Setup.names (d : Setup M) (N : M.Domain) : Setup M := {d with N := N}

theorem State.Valid.change_names (hp : p.Valid I d H α)
    (sub : ∀ i, M.mem i α → ∀ t, Entry_d M i t N → Entry_d M i t d.N) :
    p.Valid I (d.names N) H α := by
  refine ⟨hp.graph,hp.sub,hp.small,hp.family,?_⟩
  intro i f hf x y edge same B R τ slot name
  exact hp.rule i f hf x y edge same B R τ slot (sub i (hp.idx hf) τ name)

theorem Stage.change_names (O : Stage I d H α B R)
    (same : ∀ i, M.mem i α → ∀ t, Entry_d M i t d.N ↔ Entry_d M i t N) :
    Stage I (d.names N) H α B R := by
  refine ⟨fun x => (O.1 x).trans (or_congr ?_ Iff.rfl),O.2⟩
  rw [positive_iff (d := d),positive_iff (d := d.names N)]
  exact ⟨fun ⟨p,k,h⟩ => ⟨p,k,h.change_names fun i hi t => (same i hi t).mpr⟩,
    fun ⟨p,k,h⟩ => ⟨p,k,h.change_names (N := d.N) fun i hi t => (same i hi t).mp⟩⟩

set_predicate SameStage / sameStage_m (H K α) in M :=
  ⟪∀ B R, AtStage(H,α,B,R) ↔ AtStage(K,α,B,R)⟫

namespace Tower
variable (left : Tower Z d Λ H) (right : Tower Z (d.names N) Λ' K)
  (oa : M.IsOrdinal α) (al : α = Λ ∨ M.mem α Λ) (ar : α = Λ' ∨ M.mem α Λ')
  (same : ∀ i, M.mem i α → ∀ t, Entry_d M i t d.N ↔ Entry_d M i t N)
include left right oa al ar same

/-- Compare towers of possibly different lengths by taking a least
disagreement inside the ground model. -/
theorem agree_through : SameStage H K α ∧ ∀ i, M.mem i α → SameStage H K i := by
  have zf := ZFC.models_zf_l Z
  have step : ∀ i, i = α ∨ M.mem i α → (∀ j, M.mem j i → SameStage H K j) →
      SameStage H K i := by
    intro i ia ih
    have sub : M.MemberSubset i α := ia.elim (fun e => fun _ h => e ▸ h) (oa.transitive i)
    have le {L : M.Domain} (o : M.IsOrdinal L) (lt : α = L ∨ M.mem α L) :
        i = L ∨ M.mem i L := by
      rcases ia with rfl | lt'
      · exact lt
      exact .inr (lt.elim (fun e => e ▸ lt') (fun h => o.transitive _ h _ lt'))
    obtain ⟨_,s,seq⟩ := left.seq
    obtain ⟨_,t,seq'⟩ := right.seq
    obtain ⟨B,R,hb,O⟩ := left.has i (le (seq.1.mem s.predecessor_mem) al)
    obtain ⟨C,S,hc,P⟩ := right.has i (le (seq'.1.mem t.predecessor_mem) ar)
    have O' := (O.change_names (N := N) (fun j ji => same j (sub j ji))).change_history
      (K := K) (fun j ji => ih j ji)
    obtain ⟨rfl,rfl⟩ := O'.unique Z.1 P
    intro X Y
    constructor
    · intro hx
      obtain ⟨rfl,rfl⟩ := AtStage.unique seq.2.1 hb hx
      exact hc
    · intro hx
      obtain ⟨rfl,rfl⟩ := AtStage.unique seq'.2.1 hc hx
      exact hb
  have before : ∀ i, M.mem i α → SameStage H K i := by
    obtainₛ A, read := ⟪i ∈ α | ¬ SameStage(H,K,i)⟫
    intro i hi
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,hj,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
      (show ∃ i, M.mem i A from ⟨i,(read i).mpr ⟨hi,bad⟩⟩)
    obtain ⟨ja,diff⟩ := (read j).mp hj
    apply diff
    apply step j (.inr ja)
    intro k kj
    exact Classical.byContradiction fun no =>
      least k ((read k).mpr ⟨oa.transitive j ja k kj,no⟩) kj
  exact ⟨step α (.inl rfl) before,before⟩

end Tower

theorem Tower.unique (left : Tower Z d Λ H) (right : Tower Z d Λ K) : H = K := by
  obtain ⟨_,s,seq⟩ := left.seq
  obtain ⟨_,t,seq'⟩ := right.seq
  have same := left.agree_through (N := d.N) right (seq.1.mem s.predecessor_mem)
    (.inl rfl) (.inl rfl) (fun _ _ _ => Iff.rfl)
  apply relation_eq Z.1 seq.2.1.1 seq'.2.1.1
  intro i v
  have move {H K} (tower : Tower Z d Λ H) (agree : ∀ i, i = Λ ∨ M.mem i Λ → SameStage H K i)
      (iv : Entry_d M i v H) : Entry_d M i v K := by
    obtain ⟨_,succ,dom⟩ := tower.seq
    have lt := (succ i).mp ((dom.2.2 i).mpr ⟨v,iv⟩)
    have il := lt.elim Or.inr (fun e => Or.inl (Z.1.eq_of_same_members i Λ e))
    obtain ⟨B,R,⟨a,ia,code⟩,_⟩ := tower.has i il
    obtain ⟨b,ib,pair⟩ := (agree i il B R).mp ⟨a,ia,code⟩
    have eq := (dom.2.1.2 i v a iv ia).trans (kpair_unique_l M Z.1 code pair)
    exact eq.symm ▸ ib
  have all i (le : i = Λ ∨ M.mem i Λ) : SameStage H K i :=
    le.elim (fun e => e.symm ▸ same.1) (same.2 i)
  exact ⟨move left all,move right (fun j le B R => (all j le B R).symm)⟩

/-- Moving an antichain table forward to its assigned slot leaves every
row unchanged. The inclusion can skip intermediate stages. -/
theorem Matrix.later (O : Stage (pairs Z) d H α B R) (P : Stage (pairs Z) d H β C S)
    (base : Base Z d) (ob : M.IsOrdinal β) (ba : M.MemberSubset β α)
    (mat : Matrix Z d C S F) : Matrix Z d B R F := by
  obtain ⟨π,res⟩ := O.restriction P base ob ba
  refine ⟨mat.1,fun i f hf => ?_⟩
  obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
  exact ⟨A,(res.maximal_iff (fun x h => (maxA.1.1 x h).1)).mpr maxA,fn⟩

end Erdos739.Direct
