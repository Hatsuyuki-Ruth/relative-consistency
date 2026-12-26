module

public import Erdos739.DirectBase

@[expose] public section

/-! # Lemma 4. Complete restrictions, density and descent of decisions -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {ω θ L E Λ C S F π : M.Domain}

theorem Tower.ordinal (tower : Tower Z d Λ H) (ol : M.IsOrdinal Λ) (slot : AtStage H α B R) :
    M.IsOrdinal α := by
  obtain ⟨γ,s,seq⟩ := tower.seq
  obtain ⟨v,av,_⟩ := slot
  exact (KP.successor_isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z)) ol s).mem
    ((seq.2.2 α).mpr ⟨v,av⟩)

/-- A single internal map works for every positive condition and every
earlier name. This includes the identity restriction and limits. -/
structure Restriction (Z : M.Models ZFC) (d : Setup M) (B R C S β π : M.Domain) : Prop where
  cut : CutMap (pairs Z) B C d.z β π
  complete : Projection M B R d.z C S d.z π
  single : ∀ {u a c}, Entry_d M u a π → Entry_d M u c π → a = c
  subset : M.MemberSubset C B
  order : ∀ {x y}, M.mem x C → M.mem y C → (Entry_d M y x S ↔ Entry_d M y x R)
  fixes : ∀ {a}, M.mem a C → a ≠ d.z → Entry_d M a a π
  weaker : ∀ {u a}, Entry_d M u a π → Below_d M B R d.z u a
  intersection : ∀ {G}, Generic_d M B R d.z G →
    ∀ a, Projected M π C S G a ↔ M.mem a C ∧ G a
  equality : ∀ {u a σ τ}, Entry_d M u a π → Name_d M C σ → Name_d M C τ →
    (Eq_force_d M B R d.z u σ τ ↔ Eq_force_d M C S d.z a σ τ)
  entry : ∀ {u a τ x y}, Entry_d M u a π → Name_d M C τ →
    (Nentry_d B R d.z d.b τ x y u ↔ Nentry_d C S d.z d.b τ x y a)

theorem Stage.restriction (O : Stage (pairs Z) d H α B R) (P : Stage (pairs Z) d H β C S)
    (base : Base Z d) (ob : M.IsOrdinal β) (ba : M.MemberSubset β α) :
    ∃ π, Restriction Z d B R C S β π := by
  have ok := base.toValid
  obtain ⟨π,cut,proj⟩ := O.projection_exists P ba ok ob
  obtain ⟨bc,_,top⟩ := base.top P
  exact ⟨π,cut,proj,O.functional P cut,O.inclusion P ba,O.order_iff P ba,O.fixes P ba cut,
    O.below_cut P ba ok cut,fun gen _ => O.projected_iff P ba ok cut gen,
    O.eq_force_iff P ba ok cut proj,fun ua nt =>
      O.entry_iff P ba ok cut proj ua nt bc (top _ ((cut _ _).mp ua).2.2.1)⟩

/-- Meet the two requirements together, with no prior assumption that
the column is present. -/
theorem Stage.dense (O : Stage (pairs Z) d H α B R) (ok : d.Valid Z)
    (ia : M.mem ξ α) (xl : M.mem x d.L) (ub : M.mem u B) (un : u ≠ d.z) :
    ∃ v, Below_d M B R d.z v u ∧ ∃ q : State M, q.Code v ∧
      M.mem ξ q.support ∧ M.mem x q.graph.length := by
  obtain ⟨p,pu,hp⟩ := O.unpack ub un
  obtain ⟨q,hq,le,iq,xq⟩ := hp.include_column ok ia xl
  obtain ⟨v,qv⟩ := q.code_exists (ZFC.models_zf_l Z)
  exact ⟨v,O.below ok qv hq pu hp le,q,qv,iq,xq⟩

/-- Lemma 4 for every internal sequence of choices. The proof is
uniform in N, even when it is only a partial table. No assumptions
about eventual coverage of maps or about cardinal arithmetic enter. -/
theorem lemmaFour (params : Prep.Parameters (pairs Z) ω θ L E) (ol : M.IsOrdinal Λ) :
    ∃ z b, ∀ N, let d : Setup M := ⟨ω,θ,L,E,z,b,N⟩
      Base Z d ∧ ∃ H, Tower Z d Λ H ∧
        ∀ α B R, AtStage H α B R →
          Cond_order_d M B R z ∧ M.mem b B ∧ b ≠ z ∧
          (∀ β C S, AtStage H β C S → M.MemberSubset β α →
            ∃ π, Restriction Z d B R C S β π) ∧
          (∀ x, M.mem x L → ∀ u, M.mem u B → u ≠ z →
            ∃ v, Below_d M B R z v u ∧ ∃ q : State M, q.Code v ∧ M.mem x q.graph.length) ∧
          ∀ ξ, M.mem ξ α → (∃ F, ColumnTable M B z ξ F ∧ ColumnOrder M B R z L ω F) ∧
            ∀ x, M.mem x L → ∀ u, M.mem u B → u ≠ z →
              ∃ v, Below_d M B R z v u ∧ ∃ q : State M, q.Code v ∧
                M.mem ξ q.support ∧ M.mem x q.graph.length := by
  obtain ⟨z,b,all⟩ := common_base params
  refine ⟨z,b,fun N => ?_⟩
  have base := all N
  have ok := base.toValid
  obtain ⟨H,tower⟩ := recursive_orders ok ol
  refine ⟨base,H,tower,fun α B R slot => ?_⟩
  have O := tower.sound slot
  obtain ⟨bb,bn,_⟩ := base.top O
  refine ⟨O.order,bb,bn,fun _ _ _ s => O.restriction (tower.sound s) base (tower.ordinal ol s),
    fun _ xl _ => O.length_dense ok xl,fun i ia => ?_⟩
  obtain ⟨F,tab⟩ := O.column_table ok i
  exact ⟨⟨F,tab,O.column_order ok ia tab⟩,fun _ xl _ => O.dense ok ia xl⟩

end Erdos739.Direct
