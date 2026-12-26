module

public import Erdos739.QData

@[expose] public section

/-! # Extending Q by marks and blanks -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}

theorem succ_lt (Z : M.Models ZF) (lim : M.IsLimitOrdinal L)
    (xy : M.mem x L) (succ : M.SuccessorOf y x) : M.mem y L := by
  obtain ⟨v, vl, xv⟩ := lim.2.2 x xy
  have k := ZF.modelsKP Z
  apply ordinal_down_l k (KP.successor_isOrdinal k (lim.1.mem xy) succ) lim.1 _ vl
  intro a ha
  exact ((succ a).mp ha).elim ((lim.1.mem vl).transitive x xv a)
    fun eq => (Z.1.eq_of_same_members a x eq).symm ▸ xv

theorem larger (Z : M.Models ZF) (lim : M.IsLimitOrdinal L)
    (xl : M.mem x L) (yl : M.mem y L) :
    ∃ b, M.mem b L ∧ M.mem x b ∧ M.mem y b := by
  obtain ⟨s, sl, xs⟩ := lim.2.2 x xl
  obtain ⟨v, vl, yv⟩ := lim.2.2 y yl
  rcases lim.1.compare_eq_l Z.1 xl yl with eq | xy | yx
  · exact ⟨s, sl, xs, eq ▸ xs⟩
  · exact ⟨v, vl, (lim.1.mem vl).transitive y yv x xy, yv⟩
  · exact ⟨s, sl, xs, (lim.1.mem sl).transitive x xs y yx⟩

theorem length_limit {Z : M.Models ZFC} {E}
    (params : Prep.Parameters (pairs Z) ω θ L E) : M.IsLimitOrdinal L :=
  ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l Z) (pairs Z) params.omega
    (ZF.omega_cardinal_l (pairs Z) (ZFC.models_zf_l Z) params.omega) params.second_infinite

/-- A condition with no tops or records exists at each successor length. -/
theorem blank (I : 𝒞.Interpretation M) (ω θ : M.Domain) (Z : M.Models ZF)
    (rl : M.mem ρ L) (s : M.SuccessorOf ρ x) :
    ∃ p : State M, p.Valid I ω θ L ∧ p.length = ρ := by
  obtain ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have rel : M.IsSetRelation I e := fun t ht => (empty t ht).elim
  have no a b : ¬ M.PairMember I a b e := fun ⟨t, _, ht⟩ => empty t ht
  have none y : ¬ ∃ x, M.PairMember I x y e := fun ⟨x, h⟩ => no x y h
  refine ⟨⟨ρ,e,e,e⟩, ⟨rl, ⟨x,s⟩, ⟨rel, fun a b h => (no a b h).elim,
    ⟨rel, fun a b _ h => (no a b h).elim⟩, fun a b h => (no a b h).elim,
    fun y h => (none y h).elim⟩, ⟨rel, fun y h => (none y h).elim⟩, ?_⟩, rfl⟩
  intro δ _ cf _
  obtain ⟨_, seq⟩ := cf.2.1
  exact ⟨δ, oc_self_club_l seq.isLimitOrdinal, fun η _ => none η⟩

/-- At a fresh limit δ the predecessor of the old length bounds every
record strictly below δ. This also handles the first new position. -/
theorem tail (Z : M.Models ZF) (ol : M.IsOrdinal L)
    (h : p.Valid I ω θ L) (dl : M.mem δ L) (lim : M.IsLimitOrdinal δ)
    (new : ¬ M.mem δ p.length) :
    ∃ C, Oc_club_d δ C ∧ ∀ η, M.mem η C → ¬ M.mem η p.length := by
  obtain ⟨a, s⟩ := h.2.1
  have ar := s.predecessor_mem
  have ad : M.mem a δ := by
    rcases ol.compare_eq_l Z.1 (ol.transitive _ h.1 a ar) dl with eq | ad | da
    · exact (new (eq ▸ ar)).elim
    · exact ad
    · exact (new ((ol.mem h.1).transitive a ar δ da)).elim
  obtain ⟨C, club, read⟩ := oc_tail_club_l (ZF.modelsKP Z) lim ad
  refine ⟨C, club, fun η hc hr => ?_⟩
  have ae := ((read η).mp hc).2
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z) a
  exact ((s η).mp hr).elim (fun ea => irr ((lim.1.mem ad).transitive η ea a ae))
    fun eq => irr (Z.1.eq_of_same_members η a eq ▸ ae)

/-- Mark all fresh points of cofinality θ. No table needs any new entry. -/
theorem State.Valid.grow (Z : M.Models ZF) (ol : M.IsOrdinal L)
    (h : Valid I ω θ L p) (sub : M.MemberSubset p.length ρ) (rl : M.mem ρ L)
    (s : M.SuccessorOf ρ x) :
    Valid I ω θ L {p with length := ρ} ∧ Extends I {p with length := ρ} p := by
  obtain ⟨rel, label, rest⟩ := h.tops
  obtain ⟨recRel, recs⟩ := h.recs
  refine ⟨⟨rl, ⟨x,s⟩, ⟨rel, ?_, rest⟩, ⟨recRel, ?_⟩, ?_⟩,
    sub, fun _ _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
  · intro a b edge
    exact ⟨sub b (label a b edge).1, (label a b edge).2⟩
  · intro a e
    exact ⟨sub a (recs a e).1, (recs a e).2⟩
  · intro δ dr cf mark
    by_cases old : M.mem δ p.length
    · exact h.marks δ old cf mark
    obtain ⟨_, seq⟩ := cf.2.1
    obtain ⟨C, club, fresh⟩ := tail Z ol h (ol.transitive ρ rl δ dr) seq.isLimitOrdinal old
    exact ⟨C, club, fun η hc e => fresh η hc (recs η e).1⟩

theorem State.Valid.past (Z : M.Models ZF) (lim : M.IsLimitOrdinal L)
    (h : Valid I ω θ L p) (xl : M.mem x L) :
    ∃ q : State M, q.Valid I ω θ L ∧ q.Extends I p ∧ M.mem x q.length := by
  obtain ⟨a, al, ra, xa⟩ := larger Z lim h.1 xl
  obtain ⟨s, hs⟩ := KP.exists_successor (ZF.modelsKP Z) a
  have sl := succ_lt Z lim al hs
  have sub : M.MemberSubset p.length s := fun t ht =>
    (hs t).mpr (.inl ((lim.1.mem al).transitive _ ra t ht))
  have grow := h.grow Z lim.1 sub sl hs
  exact ⟨_, grow.1, grow.2, (hs x).mpr (.inl xa)⟩

end Erdos739.Q
