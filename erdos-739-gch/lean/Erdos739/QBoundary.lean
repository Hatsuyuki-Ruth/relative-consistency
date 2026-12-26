module

public import Erdos739.QExtension
public import YesMetaZFC.SetTheory.Card.Cofinality.Existence
public import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence

@[expose] public section

/-!
# Limit boundaries for Lemma 3(i)

R is a cofinal set of interval endpoints. At each t ∈ S ⊆ R the
construction will prescribe the same colour. The only tests that can be
cofinal at an accumulation point of R must have their whole prefix in S.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}
variable {R S : M.Domain}

structure Guide (I : 𝒞.Interpretation M) (A D β R S : M.Domain) : Prop where
  cofinal : M.IsCofinalSubset R β
  sub : M.MemberSubset S R
  clear : ∀ t, M.mem t S → ∀ v, M.mem v R → M.mem v t →
    ∀ x, M.PairMember I x t A → M.mem v x
  limit : ∀ δ, M.IsOrdinal δ → M.MemberSubset δ β → Oc_acc_d R δ →
    ∀ y U, Test I A D y U → Oc_acc_d U δ → ∀ x, M.mem x U → M.mem x δ → M.mem x S

theorem State.Valid.unique_test (Z : M.Models ZF) (lt : M.mem ω θ)
    (h : Valid I ω θ L p) (u : Test I p.graph p.records y U) (v : Test I p.graph p.records y V) :
    U = V := by
  have same {A} (a : Row I A y U) (b : Row I A y V) :=
    Z.1.eq_of_same_members U V fun x => (a.2 x).trans (b.2 x).symm
  have diff {W X} (a : Row I p.graph y W) (b : Row I p.records y X) : False := by
    have eq := (h.recs.2 y b.1).2.1.eq (h.tops.2.2.2.2 y a.1).1
    exact KP.mem_irrefl_d (ZF.modelsKP Z) θ (eq ▸ lt)
  rcases u with a | a <;> rcases v with b | b
  · exact same a b
  · exact (diff a b).elim
  · exact (diff b a).elim
  · exact same a b

/-- A test cofinal at δ either ends there or has an exact recorded prefix. -/
theorem State.Valid.boundary (Z : M.Models ZF) (h : Valid I ω θ L p)
    (od : M.IsOrdinal δ) (u : Test I p.graph p.records y U) (acc : Oc_acc_d U δ) :
    ∃ W, Test I p.graph p.records δ W ∧ ∀ x, M.mem x W ↔ M.mem x U ∧ M.mem x δ := by
  have co := (h.test Z u).2.1
  have k := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l k od co.1.1 with eq | dy | yd
  · subst δ
    exact ⟨U,u,fun x => ⟨fun xu => ⟨xu,co.2.1 x xu⟩,And.left⟩⟩
  · obtain ⟨W,row,cut⟩ := h.limit_test Z u dy acc
    exact ⟨W,.inr row,cut⟩
  · obtain ⟨x,_,yx,xu⟩ := acc.2 y yd
    exact (KP.mem_irrefl_d k y (co.1.1.transitive x (co.2.1 x xu) y yx)).elim

/-- With a test at β, take its points as the rightmost vertices of the
successive intervals. Spacing makes all these prescriptions possible. -/
theorem State.Valid.test_guide (Z : M.Models ZF) (lt : M.mem ω θ)
    (h : Valid I ω θ L p) (u : Test I p.graph p.records β U) :
    Guide I p.graph p.records β U U := by
  obtain ⟨_,co,sp,_⟩ := h.test Z u
  refine ⟨co,fun _ => id,?_,?_⟩
  · intro t tu v vu vt x xt
    obtain ⟨_,tx,b,bx,tb⟩ := h.ladders.1 x t xt
    have ox := (co.1.1.mem (co.2.1 t tu)).mem tx
    exact ox.transitive b bx v (sp.below (ox.mem bx) vu tu vt tb)
  · intro δ od _ acc y V v av x xv xd
    obtain ⟨W,w,cut⟩ := h.boundary Z od u acc
    obtain ⟨X,t,cut'⟩ := h.boundary Z od v av
    have eq := h.unique_test Z lt w t
    subst X
    exact ((cut x).mp ((cut' x).mpr ⟨xv,xd⟩)).1

theorem State.Valid.empty_guide (Z : M.Models ZF) (h : Valid I ω θ L p)
    (none : ∀ U, ¬ Test I p.graph p.records β U) (co : M.IsCofinalSubset R β)
    (avoid : ∀ δ, M.mem δ β → Oc_acc_d R δ → ∀ U, ¬ Test I p.graph p.records δ U) :
    ∃ S, Guide I p.graph p.records β R S := by
  have k := ZF.modelsKP Z
  obtain ⟨S,emp⟩ := KP.exists_empty k
  refine ⟨S,co,fun t ts => (emp t ts).elim,fun t ts => (emp t ts).elim,?_⟩
  intro δ od sub acc y U u au
  obtain ⟨W,w,_⟩ := h.boundary Z od u au
  rcases KP.ordinal_trichotomy_l k od co.1.1 with eq | db | bd
  · exact (none W (eq ▸ w)).elim
  · exact (avoid δ db acc W w).elim
  · exact (KP.mem_irrefl_d k β (sub β bd)).elim

variable {Z : M.Models ZFC} (params : Prep.Parameters (pairs Z) ω θ L E)
include params

/-- Below λ every nonzero limit has cofinality either ω or θ. -/
theorem cofinality_cases (bl : M.mem β L) (lim : M.IsLimitOrdinal β) :
    M.IsCofinality (pairs Z) ω β ∨ M.IsCofinality (pairs Z) θ β := by
  have zf := ZFC.models_zf_l Z
  let J := pairs Z
  obtain ⟨κ,cf⟩ := ZF.cofinality_exists_l J zf lim
  have kb := cf.2.2 β (lim.hasCofinalOrdinalSequence_self zf J)
  have kl : M.mem κ L := kb.elim (fun eq => eq.symm ▸ bl) (params.lambda.1.transitive β bl κ)
  have small := (params.lambda.2 κ cf.1.1).mp kl
  rcases cf.1.eq_or_mem_of_cardinalLessOrEqual zf J (params.theta.isCardinal zf J) small with eq | lt
  · exact .inr (eq ▸ cf)
  obtain ⟨_,seq⟩ := cf.2.1
  obtain ⟨_,ran,_⟩ := seq.isLimit.2.2
  exact .inl (countable_cofinality params lt seq ran)

/-- If β has no test, take an ω-sequence or thin the club at a mark to a
θ-sequence. Only the latter has proper accumulation points. They lie in the club
and have cofinality ω, excluding both tops and records. -/
theorem State.Valid.guide (h : Valid (pairs Z) ω θ L p)
    (br : M.mem β p.length) (lim : M.IsLimitOrdinal β) :
    ∃ R S, Guide (pairs Z) p.graph p.records β R S := by
  have zf := ZFC.models_zf_l Z
  have k := ZF.modelsKP zf
  let J := pairs Z
  have lt := params.omega_lt zf
  by_cases some : ∃ U, Test J p.graph p.records β U
  · obtain ⟨U,u⟩ := some
    exact ⟨U,U,h.test_guide zf lt u⟩
  have none U (u : Test J p.graph p.records β U) : False := some ⟨U,u⟩
  rcases cofinality_cases params (params.lambda.1.transitive _ h.1 β br) lim with cf | cf
  · obtain ⟨f,seq⟩ := cf.2.1
    obtain ⟨R,ran,_⟩ := seq.isLimit.2.2
    refine ⟨R,h.empty_guide zf none (seq.range_isCofinalSubset Z.1 ran) ?_⟩
    intro δ db acc
    obtain ⟨i,iw,_,_,_,cg,_⟩ := cofinal_prefix zf seq ran db acc
    exact (KP.mem_irrefl_d k i (params.omega.subset_limitOrdinal k
      (cg.length_isLimitOrdinal zf) i iw)).elim
  have mark : ¬ ∃ x, M.PairMember J x β p.graph := by
    intro e
    obtain ⟨U,_,row,_⟩ := (h.tops.2.2.2.2 β e).2
    exact none U (.inl ⟨e,row⟩)
  obtain ⟨C,club,avoid⟩ := h.marks β br cf mark
  have co : M.IsCofinalSubset C β :=
    ⟨lim,club.1.1,fun x => ⟨club.2 x,fun ⟨a,ac,xa⟩ =>
      lim.1.transitive a (club.1.1 a ac) x xa⟩⟩
  obtain ⟨f,seq,vals⟩ := ZF.cofinal_subset_sequence_l J zf cf co
  obtain ⟨R,ran,_⟩ := seq.isLimit.2.2
  have rc : M.MemberSubset R C := by
    intro a ar
    obtain ⟨i,ia⟩ := (ran a).mp ar
    exact vals i a ia
  refine ⟨R,h.empty_guide zf none (seq.range_isCofinalSubset Z.1 ran) ?_⟩
  intro δ db acc U u
  rcases u with top | recd
  · obtain ⟨i,it,_,_,_,cg,rg⟩ := cofinal_prefix zf seq ran db acc
    have eq := (countable_cofinality params it cg rg).eq (h.tops.2.2.2.2 δ top.1).1
    exact KP.mem_irrefl_d k θ (eq ▸ lt)
  · apply avoid δ _ recd.1
    apply club.mem_of_limit_subset_l (acc.limit_l (lim.1.mem db)) db
    intro v vd
    obtain ⟨a,ad,va,ar⟩ := acc.2 v vd
    exact ⟨a,ad,va,rc a ar⟩

end Erdos739.Q
