module

public import Erdos739.DirectPrefix
public import Erdos739.DirectSlots

@[expose] public section

/-! # A uniform schedule for the name recursion

First ignore equation (4) by giving the order an empty name table.
Its carrier bounds all final carriers. Count the possible matrices in
that one set, and assign each matrix a cofinal set of slots. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {Z : M.Models ZFC}
  {α β γ δ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
  {F i j k ρ σ η A P D U V Y L θ ω E Λ C S t p q : M.Domain}

set_predicate Assigned / assigned_m (J U ξ F) in M :=
  ⟪∃ α j p, entry_sat_l(F,j,U) ∧ kpair0_sat_l(p,α,j) ∧ entry_sat_l(p,ξ,J)⟫

structure Plan (Z : M.Models ZFC) (d : Setup M) (Λ J U : M.Domain) : Prop where
  unique : ∀ {ξ F T}, Assigned J U ξ F → Assigned J U ξ T → F = T
  frequent : ∀ {N H B R F δ}, Tower Z (d.names N) Λ H → AtStage H Λ B R →
    Matrix Z (d.names N) B R F → M.mem δ Λ →
    ∃ ξ, M.mem ξ Λ ∧ M.MemberSubset δ ξ ∧ Assigned J U ξ F

theorem plan_exists (ok : d.Valid Z) (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    ∃ J U, Plan Z d Λ J U := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨X,Y,loose⟩ := stage_exists zf (pairs Z) (d.names d.z) ok.params.lambda.1 d.z Λ
  have empty : (d.names d.z).Valid Z := ⟨ok.params,ok.zero⟩
  obtain ⟨V,⟨U,number⟩,pool⟩ := matrix_pool ok hart gch (loose.final_size empty gch hart)
  obtain ⟨_,inf,_⟩ := successor_sizes ok hart
  obtain ⟨P,J,prod,inj,later⟩ := bookkeeping_slots ok.params.omega inf
  have pair : Pairing (pairs Z) Λ J := ⟨P,prod,inj⟩
  refine ⟨J,U,?_,?_⟩
  · rintro ξ F T ⟨a,j,p,fj,aj,pi⟩ ⟨b,k,q,tk,bk,qi⟩
    have eq := (pair.decode (x := a) (y := j) (a := b) (b := k)
      (c := ξ) ⟨p,aj,pi⟩ ⟨q,bk,qi⟩).2
    exact number.2 F T j fj (eq.symm ▸ tk)
  · intro N H B R F δ tower slot mat dl
    have good : (d.names N).Valid Z := ⟨ok.params,ok.zero⟩
    have O := tower.sound slot
    have sub : M.MemberSubset B X := by
      intro x xb
      apply (loose.1 x).mpr
      rcases (O.1 x).mp xb with pos | eq
      · obtain ⟨p,px,hp⟩ := (positive_iff (d := d.names N)).mp pos
        have weak := hp.change_names (N := d.z)
          (fun _ _ _ ⟨a,_,az⟩ => (ok.zero a az).elim)
        have valid : p.Valid (pairs Z) (d.names d.z) d.z Λ := weak.change_history
          (fun _ _ _ _ ⟨_,⟨a,_,az⟩,_⟩ => (ok.zero a az).elim)
        exact .inl ((positive_iff (d := d.names d.z)).mpr ⟨p,px,valid⟩)
      · exact .inr eq
    have cc := tower.chain_condition good hart gch slot
    have fv := pool B R sub cc F mat
    obtain ⟨j,jl,fj⟩ := number.1.2.2 F fv
    obtain ⟨ξ,il,packed⟩ := pair.pack dl jl
    obtain ⟨p,code,pi⟩ := packed
    exact ⟨ξ,il,later δ j ξ ⟨p,code,pi⟩,δ,j,p,fj,code,pi⟩

/-- For any completed name table, every matrix on the final order is
scheduled at a stage where its rows are already maximal antichains. -/
theorem Plan.locate (plan : Plan Z d Λ J U) (base : Base Z (d.names N))
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L) (tower : Tower Z (d.names N) Λ H)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
    (slot : AtStage H Λ B R) (mat : Matrix Z (d.names N) B R F) :
    ∃ ξ C S, M.mem ξ Λ ∧ AtStage H ξ C S ∧ Assigned J U ξ F ∧ Matrix Z (d.names N) C S F := by
  obtain ⟨δ,X,Y,dl,early,small⟩ := mat.earlier base.toValid hart tower gch slot base
  obtain ⟨ξ,il,di,scheduled⟩ := plan.frequent tower slot mat dl
  obtain ⟨C,S,step,O⟩ := tower.has ξ (.inr il)
  exact ⟨ξ,C,S,il,step,scheduled,small.later O (tower.sound early) base (hart.1.mem dl) di⟩

end Erdos739.Direct
