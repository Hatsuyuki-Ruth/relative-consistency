module

public import Erdos739.QFresh

@[expose] public section

/-! # Adjoining the top, its label and all its records as internal sets -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}

structure Added (I : 𝒞.Interpretation M) (p q : State M) (b y U : M.Domain) : Prop where
  len : M.SuccessorOf q.length y
  graph : M.IsSetRelation I q.graph
  labels : M.IsSetRelation I q.labels
  records : M.IsSetRelation I q.records
  edge : ∀ a t, M.PairMember I a t q.graph ↔ M.PairMember I a t p.graph ∨ t = y ∧ M.mem a U
  label : ∀ t c, M.PairMember I t c q.labels ↔ M.PairMember I t c p.labels ∨ t = y ∧ c = b
  record : ∀ a t, M.PairMember I a t q.records ↔ M.PairMember I a t p.records ∨
    M.mem t y ∧ Oc_acc_d U t ∧ M.mem a U ∧ M.mem a t

theorem install (Z : M.Models ZF) (o : M.IsOrdinal L)
    (h : p.Valid I ω θ L) (d : Fresh I θ L p.length b y U) :
    ∃ q : State M, Added I p q b y U := by
  obtain ⟨σ, os, s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (o.mem d.bound)
  have ys := s.predecessor_mem
  have rs := (s p.length).mpr (.inl (d.old Z))
  have sub := os.transitive p.length rs
  have us : M.MemberSubset U σ := fun a au => (s a).mpr (.inl ((d.cofinal Z).2.1 a au))
  obtainₛ F, fr, edge := ⟪a, t ∈ σ | pairIn(a,t,p.graph) ∨ t = y ∧ a ∈ U⟫ using I
  obtainₛ S, sr, label := ⟪t, c ∈ σ | pairIn(t,c,p.labels) ∨ t = y ∧ c = b⟫ using I
  obtainₛ H, hr, record := ⟪a, t ∈ σ | pairIn(a,t,p.records) ∨
    t ∈ y ∧ Oc_acc_d(U,t) ∧ a ∈ U ∧ a ∈ t⟫ using I
  refine ⟨⟨σ,F,S,H⟩, s, fr.1, sr.1, hr.1, ?_, ?_, ?_⟩
  · intro a t
    refine (edge a t).trans ⟨fun e => e.2.2, fun e => ?_⟩
    rcases e with e | ⟨rfl, au⟩
    · obtain ⟨tr, at', _⟩ := h.ladders.1 a t e
      exact ⟨os.transitive t (sub t tr) a at', sub t tr, .inl e⟩
    · exact ⟨us a au, ys, .inr ⟨rfl, au⟩⟩
  · intro t c
    refine (label t c).trans ⟨fun e => e.2.2, fun e => ?_⟩
    rcases e with e | ⟨rfl, rfl⟩
    · obtain ⟨tr, ct⟩ := h.tops.label (o.mem h.1) e
      exact ⟨sub t tr, os.transitive t (sub t tr) c ct, .inl e⟩
    · exact ⟨ys, (s _).mpr (.inl d.below), .inr ⟨rfl, rfl⟩⟩
  · intro a t
    refine (record a t).trans ⟨fun e => e.2.2, fun e => ?_⟩
    rcases e with e | ⟨ty, acc, au, at'⟩
    · obtain ⟨tr, _, _, _, W, f, row, seq, ran, _⟩ := h.recs.2 t ⟨a,e⟩
      have at' := (seq.range_isCofinalSubset Z.1 ran).2.1 a ((row a).mpr e)
      exact ⟨os.transitive t (sub t tr) a at', sub t tr, .inl e⟩
    · exact ⟨us a au, (s t).mpr (.inl ty), .inr ⟨ty, acc, au, at'⟩⟩

namespace Added
variable (Z : M.Models ZF) (d : Fresh I θ L p.length b y U) (a : Added I p q b y U)
include Z d a

theorem extends_old : q.Extends I p := by
  have oy := (d.cofinal Z).1.1
  refine ⟨fun t tr => (a.len t).mpr (.inl (oy.transitive _ (d.old Z) t tr)), fun t tr => ?_⟩
  have ne : t ≠ y := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) y
    (eq ▸ oy.transitive _ (d.old Z) t tr)
  exact ⟨fun x => (a.edge x t).trans (or_iff_left fun h => ne h.1),
    fun c => (a.label t c).trans (or_iff_left fun h => ne h.1),
    fun x => (a.record x t).trans (or_iff_left fun h => d.new_acc Z h.1 h.2.1 tr)⟩

theorem new_row (h : p.Valid I ω θ L) : Row I q.graph y U := by
  have cy := d.cofinal Z
  obtain ⟨x, xu, _⟩ := (cy.2.2 b).mp d.below
  refine ⟨⟨x, (a.edge x y).mpr (.inr ⟨rfl,xu⟩)⟩, fun t => ?_⟩
  refine ⟨fun tu => (a.edge t y).mpr (.inr ⟨rfl,tu⟩), fun e => ?_⟩
  rcases (a.edge t y).mp e with old | new
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) y
      (cy.1.1.transitive _ (d.old Z) y (h.ladders.1 t y old).1)).elim
  · exact new.2

theorem prefixes (h : p.Valid I ω θ L) : Prefixes I q.records y U := by
  intro η ey acc x
  refine ⟨fun e => ?_, fun u => (a.record x η).mpr (.inr ⟨ey,acc,u⟩)⟩
  rcases (a.record x η).mp e with old | new
  · exact (d.new_acc Z ey acc (h.recs.2 η ⟨x,old⟩).1).elim
  · exact new.2.2

theorem spaced (h : p.Valid I ω θ L) : Spaced I q.labels U := by
  intro t tu c tc _
  have cy := d.cofinal Z
  have ty := cy.2.1 t tu
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z) t
  rcases (a.label t c).mp tc with old | ⟨eq, _⟩
  · have tr := (h.tops.label (cy.1.1.mem (d.old Z)) old).1
    exact (irr ((cy.1.1.mem ty).transitive _ (d.above Z tu) t tr)).elim
  · exact (irr (eq.symm ▸ ty)).elim

end Added

/-- Every initial cut inherits spacing. An accumulation point of the cut
is already an accumulation point of the original test. -/
theorem cut_rules (oy : M.IsOrdinal y) (ey : M.mem η y)
    (sp : Spaced I P U) (pref : Prefixes I D y U)
    (cut : ∀ x, M.mem x V ↔ M.mem x U ∧ M.mem x η) :
    Spaced I P V ∧ Prefixes I D η V := by
  have sub : M.MemberSubset V U := fun x xv => ((cut x).mp xv).1
  constructor
  · rintro t tv c tc ⟨x,xv,xt⟩
    obtain ⟨a, ac, bd⟩ := sp t (sub t tv) c tc ⟨x,sub x xv,xt⟩
    exact ⟨a, ac, fun z zv => bd z (sub z zv)⟩
  · intro δ de acc x
    have au : Oc_acc_d U δ := by
      obtain ⟨z, zd, zv⟩ := acc.1
      refine ⟨⟨z,zd,sub z zv⟩, fun a ad => ?_⟩
      obtain ⟨t, td, at', tv⟩ := acc.2 a ad
      exact ⟨t, td, at', sub t tv⟩
    exact (pref δ (oy.transitive η ey δ de) au x).trans
      ⟨fun h => ⟨(cut x).mpr ⟨h.1,(oy.mem ey).transitive δ de x h.2⟩, h.2⟩,
        fun h => ⟨sub x h.1,h.2⟩⟩

end Erdos739.Q
