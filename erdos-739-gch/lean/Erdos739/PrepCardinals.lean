module

public import Erdos739.PrepChainCondition

@[expose] public section

/-! # CH and preservation of the old second uncountable cardinal -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing

theorem ground_gch (Z : M.Models ZFC) (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    GCH_d (pairs Z) := by
  rw [Structure.satisfiesSentence_iff] at gch
  obtain ⟨a⟩ := M.nonempty
  exact (gch_sat_l (pairs Z) Z.1 ⟨Fin.elim0,fun _ => a⟩).mp (gch _)

variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop} (r : Run M B R z G)
  (O : ProductOrder (pairs r.zfc) ω θ L E B R z) (params : Parameters (pairs r.zfc) ω θ L E)
include O params

/-- This part of GCH only needs closure. The check image of the old
power set of ω is the entire power set in the extension. -/
theorem continuum (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    r.N.SatisfiesSentence (ch_sentence_l kpair_convention_l) := by
  have zf := ZFC.models_zf_l r.zfc
  let I := pairs r.zfc
  obtain ⟨P,hP⟩ := ZF.exists_powerSet zf ω
  have keep := preservation r O params
  have full : r.N.IsPowerSetOf (r.j P) (r.j ω) := by
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (r.full P y).mp hy
      exact up_subset r ((hP x).mp hx)
    · intro sub
      obtain ⟨x,hx,rfl⟩ := keep.reals y sub
      exact r.mem.mpr ((hP x).mpr hx)
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I zf params.omega, ZF.exists_inclusionInjection zf I (fun _ => id)⟩
  obtain ⟨f,bij⟩ := ground_gch r.zfc gch ω ω P θ params.omega inf hP params.theta
  rw [Structure.satisfiesSentence_iff]
  intro ρ
  exact (ch_sat_l (pairs r.extZ) r.extZ.1 ⟨Fin.elim0,ρ⟩).mpr
    ⟨r.j ω,r.j P,r.j θ,r.omega params.omega,full,keep.omegaOne,
      r.j f,image_injection_l (N := r.N) r.j r.inj r.full bij.1⟩

/-- If antichains have size at most θ, an injection of λ into θ in the extension would give
an injection of λ into θ × θ in the ground model. -/
theorem omega_two (thin : Thinning (pairs r.zfc) ω θ L E) :
    r.N.IsHartogsNumber (pairs r.extZ) (r.j L) (r.j θ) := by
  have zf := ZFC.models_zf_l r.zfc
  let I := pairs r.zfc
  have ol := image_ordinal_l (N := r.N) r.j r.inj r.full zf.1
    (internal_foundation_l r.order zf r.gen) params.lambda.1
  apply ZF.hartogs_bound_l (pairs r.extZ) (ZFC.models_zf_l r.extZ) ol
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (r.full L a).mp ha
    obtain ⟨f,hf⟩ := (params.lambda.2 _ (params.lambda.1.mem hx)).mp hx
    exact ⟨r.j f,image_injection_l (N := r.N) r.j r.inj r.full hf⟩
  · rintro ⟨F,hF⟩
    have cc := chain_condition O params thin
    obtain ⟨W,square⟩ := ZF.exists_cartesianProduct zf I θ θ
    have self : M.CardinalLessOrEqual I θ θ := ZF.exists_inclusionInjection zf I (fun _ => id)
    obtain ⟨g,hg⟩ := ccc_injection_bound_l O.order r.zfc r.gen cc r.accepted self self square
      r.j r.inj r.full r.checks hF
    have inf : M.IsInfiniteCardinal I ω θ :=
      ⟨params.theta.isCardinal zf I,
        ZF.exists_inclusionInjection zf I (params.theta.1.transitive ω (params.omega_lt zf))⟩
    have mul := ZF.infiniteCardinal_selfMultiplication zf I params.omega
      (ZF.omega_cardinal_l I zf params.omega) inf
    obtain ⟨k,hk⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication zf I
      ⟨inf.1,Structure.Equinumerous.refl zf I θ⟩ square mul
    exact params.lambda.not_cardinalLessOrEqual (ZF.modelsKP zf)
      (ZF.exists_compositionInjection zf I hg hk)

end Erdos739.Prep
