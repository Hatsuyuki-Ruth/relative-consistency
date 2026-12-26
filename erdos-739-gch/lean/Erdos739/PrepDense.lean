module

public import Erdos739.PrepPreservation

@[expose] public section

/-! # Density and the conditions accepted by the preparation generic -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}

theorem higher (Z : M.Models ZF) (lim : M.IsLimitOrdinal θ)
    {d i} (hd : M.mem d θ) (hi : M.mem i θ) :
    ∃ h, M.mem h θ ∧ M.mem d h ∧ M.mem i h := by
  rcases lim.1.compare_eq_l Z.1 hd hi with eq | di | id
  · subst i
    obtain ⟨h, ht, dh⟩ := lim.2.2 d hd
    exact ⟨h, ht, dh, dh⟩
  · obtain ⟨h, ht, ih⟩ := lim.2.2 i hi
    exact ⟨h, ht, (lim.1.mem ht).transitive i ih d di, ih⟩
  · obtain ⟨h, ht, dh⟩ := lim.2.2 d hd
    exact ⟨h, ht, dh, (lim.1.mem ht).transitive d dh i id⟩

/-- Both lengths can be increased strictly past a given coordinate. -/
theorem State.advance (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hp : p.Valid I ω θ L E) {i} (hi : M.mem i θ) :
    ∃ q, State.Valid I ω θ L E q ∧ q.Extends p ∧ M.mem i q.height ∧ M.mem i q.length ∧
      M.mem p.height q.height ∧ M.mem p.length q.length := by
  obtain ⟨h, ht, dh, ih⟩ := higher Z (params.limit Z) hp.1 hi
  obtain ⟨s, hs, sp, sh, _⟩ :=
    State.raiseHeight Z params hp ht ((params.theta.1.mem ht).transitive _ dh)
  obtain ⟨l, lt, sl, il⟩ := higher Z (params.limit Z) hs.len hi
  obtain ⟨f, fn⟩ := ZF.exists_identityBijection Z I s.length
  obtain ⟨q, hq, qs, ql, _⟩ := State.extend_guesses Z params hs lt sl fn.1.1
  have pl : M.mem p.length l := by
    rcases params.theta.1.compare_eq_l Z.1 hp.len hs.len with eq | lt' | gt
    · exact eq.symm ▸ sl
    · exact (params.theta.1.mem lt).transitive _ sl _ lt'
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (sp.2.2.2.1 _ gt)).elim
  exact ⟨q, hq, qs.trans sp hs hq, qs.1 _ (sh.symm ▸ ih), ql.symm ▸ il,
    qs.1 _ (sh.symm ▸ dh), ql.symm ▸ pl⟩

open Erdos739.Forcing
variable {G : M.Domain → Prop}
  (r : Run M B R z G) (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (params : Parameters (pairs r.zfc) ω θ L E)

def Chosen (G : M.Domain → Prop) (p : State M) : Prop := ∃ x, G x ∧ p.Code x

include O

theorem chosen_valid (p : State M) (hp : Chosen G p) : p.Valid (pairs r.zfc) ω θ L E := by
  obtain ⟨x, gx, px⟩ := hp
  obtain ⟨s, sx, hs⟩ := O.unpack (r.gen.proper x gx).1 (r.gen.proper x gx).2
  exact sx.unique px ▸ hs

theorem chosen_directed : Directed (Chosen G) := by
  rintro p ⟨x,gx,px⟩ q ⟨y,gy,qy⟩
  obtain ⟨t, gt, tx, ty⟩ := r.common gx gy
  obtain ⟨s, st, _⟩ := O.unpack tx.1 tx.2.1
  exact ⟨s, ⟨t,gt,st⟩, O.le st px tx.2.2, O.le st qy ty.2.2⟩

/-- A predicate on states is used with a ground set of codes defining it. -/
theorem chosen_of_dense {P : State M → Prop} {D : M.Domain}
    (spec : ∀ x, M.mem x D ↔ M.mem x B ∧ ∃ d A F l U,
      Pack x d A F l U ∧ P ⟨d,A,F,l,U⟩)
    (step : ∀ p, p.Valid (pairs r.zfc) ω θ L E →
      ∃ q, State.Valid (pairs r.zfc) ω θ L E q ∧ q.Extends p ∧ P q) :
    ∃ p, Chosen G p ∧ P p := by
  have dense : Dense_d M B R z (fun x => M.mem x D) r.b := by
    intro x xb
    obtain ⟨s, sx, hs⟩ := O.unpack xb.1 xb.2.1
    obtain ⟨t, ht, ts, ok⟩ := step s hs
    obtain ⟨y, ty⟩ := t.code_exists (ZFC.models_zf_l r.zfc)
    have yx := O.below ty ht sx hs ts
    exact ⟨y, yx, (spec y).mpr ⟨yx.1, _, _, _, _, _, ty, ok⟩⟩
  obtain ⟨x, gx, xd⟩ := r.gen.meets r.b r.accepted D dense
  obtain ⟨_, d,A,F,l,U,px,ok⟩ := (spec x).mp xd
  exact ⟨⟨d,A,F,l,U⟩, ⟨x,gx,px⟩, ok⟩

include params

theorem chosen_index {a} (ha : M.mem a L) : ∃ p, Chosen G p ∧ M.mem a p.support := by
  have Z := ZFC.models_zf_l r.zfc
  obtainₛ D, spec := ⟪x ∈ B | ∃ d A F l U, Pack(x,d,A,F,l,U) ∧ a ∈ A⟫
  apply chosen_of_dense r O (P := fun p => M.mem a p.support) spec
  intro p hp
  obtain ⟨s, hs, sp, h, _⟩ := State.add_index Z params hp ha
  exact ⟨s, hs, sp, h⟩

theorem chosen_coord {i} (hi : M.mem i θ) :
    ∃ p, Chosen G p ∧ M.mem i p.height ∧ M.mem i p.length := by
  have Z := ZFC.models_zf_l r.zfc
  obtainₛ D, spec := ⟪x ∈ B | ∃ d A F l U, Pack(x,d,A,F,l,U) ∧ i ∈ d ∧ i ∈ l⟫
  apply chosen_of_dense r O (P := fun p => M.mem i p.height ∧ M.mem i p.length) spec
  intro p hp
  obtain ⟨s, hs, sp, h, k, _⟩ := State.advance Z params hp hi
  exact ⟨s, hs, sp, h, k⟩

end Erdos739.Prep
