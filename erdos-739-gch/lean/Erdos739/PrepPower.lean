module

public import Erdos739.PrepEvaluation
public import YesMetaZFC.SetTheory.Card.PowerFunction
public import YesMetaZFC.Model.Forcing.Ground.Ordinals

@[expose] public section

/-!
# The uncountable power-set bounds in the preparation extension

There are at most λ possible small families of conditions. For κ ≥ θ
the functions from κ to this pool inject into (𝒫 κ)^κ and hence into
𝒫 κ. This estimate is made in the ground model.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing YesMetaZFC.SetTheory.InnerModel
variable {ω θ L E B R z : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

include gch in
/-- One counting argument for both forcings. θ bounds antichain sizes
and L bounds the pool of possible families used by nice names. -/
theorem name_count_of_hartogs (hw : M.IsOmega ω)
    (it : M.IsInfiniteCardinal (pairs Z) ω θ) (hart : M.IsHartogsNumber (pairs Z) L θ)
    {κ U P V}
    (inf : M.IsInfiniteCardinal (pairs Z) ω κ) (tk : M.MemberSubset θ κ)
    (power : M.IsPowerSetOf P κ) (size : M.CardinalLessOrEqual (pairs Z) U L)
    (space : M.IsFunctionSpace (pairs Z) V κ U) :
    M.CardinalLessOrEqual (pairs Z) V P := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨A,ha⟩ := ZF.exists_powerSet zf θ
  have eq := ground_gch Z gch ω θ A L hw it ha hart
  obtain ⟨g,hg⟩ := eq.symm zf I
  obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection zf I tk
  have lp := compose_bound zf (show M.CardinalLessOrEqual I L A from ⟨g,hg.1⟩)
    (ZF.power_injection_l I zf ha power hj)
  obtain ⟨f,hf⟩ := compose_bound zf size lp
  obtain ⟨W,hW⟩ := ZF.exists_functionSpace zf I κ P
  obtain ⟨id',hid⟩ := ZF.exists_identityBijection zf I κ
  exact compose_bound zf (ZF.exists_functionSpaceTransportInjection zf I space hW hid hf)
    (ZF.power_function_bound_l I zf hw inf ⟨id',hid.1⟩ power hW)

include params gch in
theorem name_count {κ U P V}
    (inf : M.IsInfiniteCardinal (pairs Z) ω κ) (tk : M.MemberSubset θ κ)
    (power : M.IsPowerSetOf P κ) (size : M.CardinalLessOrEqual (pairs Z) U L)
    (space : M.IsFunctionSpace (pairs Z) V κ U) :
    M.CardinalLessOrEqual (pairs Z) V P :=
  name_count_of_hartogs gch params.omega params.infinite params.lambda inf tk power size space

section
variable {G : M.Domain → Prop} (r : Run M B R z G)
  (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (data : Parameters (pairs r.zfc) ω θ L E)

theorem lift_bound {X Y} (small : M.CardinalLessOrEqual (pairs r.zfc) X Y) :
    r.N.CardinalLessOrEqual (pairs r.extZ) (r.j X) (r.j Y) := by
  obtain ⟨f,hf⟩ := small
  exact ⟨r.j f,image_injection_l (N := r.N) r.j r.inj r.full hf⟩

include data in
/-- An uncountable cardinal in the extension is an old infinite
cardinal at least as large as the old θ. -/
theorem uncountable_old {κ}
    (inf : r.N.IsInfiniteCardinal (pairs r.extZ) (r.j ω) κ) (ne : κ ≠ r.j ω) :
    ∃ k, M.IsInfiniteCardinal (pairs r.zfc) ω k ∧ M.MemberSubset θ k ∧ r.j k = κ := by
  have zf := ZFC.models_zf_l r.zfc
  have ze := ZFC.models_zf_l r.extZ
  let I := pairs r.zfc
  let J := pairs r.extZ
  obtain ⟨k,ok,rfl⟩ := no_new_ordinals_l r.order zf r.gen (r.gen.proper _ r.accepted).1
    r.j r.checks r.full r.inj inf.1.1
  have wk : M.mem ω k := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) (data.omega.isOrdinal (ZF.modelsKP zf)) ok
        with eq | lt | gt
    · exact (ne (congrArg r.j eq.symm)).elim
    · exact lt
    · exact (ZF.cardinal_not_le_member_l J ze (ZF.omega_cardinal_l J ze (r.omega data.omega))
        (r.mem.mpr gt) inf.2).elim
  have no := ZF.cardinal_not_le_member_l J ze inf.1 (r.mem.mpr wk)
  refine ⟨k,⟨⟨ok,?_⟩,ZF.exists_inclusionInjection zf I (ok.transitive _ wk)⟩,?_,rfl⟩
  · intro α ak eq
    obtain ⟨f,hf⟩ := eq.symm zf I
    exact ZF.cardinal_not_le_member_l J ze inf.1 (r.mem.mpr ak) (lift_bound r ⟨f,hf.1⟩)
  · rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) data.theta.1 ok with eq | lt | gt
    · exact eq ▸ (show M.MemberSubset θ θ from fun _ => id)
    · exact ok.transitive _ lt
    · exact (no (lift_bound r ((data.theta.2 k ok).mp gt))).elim

/-- Each predecessor of the old Hartogs ordinal still injects into the
old base. This direction alone suffices for the upper bound. -/
theorem hartogs_lower {k m} (old : M.IsHartogsNumber (pairs r.zfc) m k)
    {μ} (new : r.N.IsHartogsNumber (pairs r.extZ) μ (r.j k)) :
    r.N.MemberSubset (r.j m) μ := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (r.full m y).mp hy
  have zf := ZFC.models_zf_l r.zfc
  have ox := image_ordinal_l (N := r.N) r.j r.inj r.full zf.1
    (internal_foundation_l r.order zf r.gen) (old.1.mem hx)
  exact (new.2 _ ox).mpr (lift_bound r ((old.2 x (old.1.mem hx)).mp hx))

include O data gch in
theorem power_bound (cc : Ccc_d M (pairs r.zfc) θ B R z) {κ P μ}
    (inf : r.N.IsInfiniteCardinal (pairs r.extZ) (r.j ω) κ) (ne : κ ≠ r.j ω)
    (pow : r.N.IsPowerSetOf P κ) (succ : r.N.IsHartogsNumber (pairs r.extZ) μ κ) :
    r.N.CardinalLessOrEqual (pairs r.extZ) P μ := by
  have zf := ZFC.models_zf_l r.zfc
  have ze := ZFC.models_zf_l r.extZ
  let I := pairs r.zfc
  obtain ⟨k,hk,tk,rfl⟩ := uncountable_old r data inf ne
  obtain ⟨U,small,pool⟩ := families data gch (order_size data gch O)
  obtain ⟨V,space⟩ := ZF.exists_functionSpace zf I k U
  obtain ⟨Q,oldPow⟩ := ZF.exists_powerSet zf k
  obtain ⟨m,hm⟩ := ZF.exists_hartogsNumber zf I k
  obtain ⟨f,hf⟩ := ground_gch r.zfc gch ω k Q m data.omega hk oldPow hm
  have count := name_count data gch hk tk oldPow small space
  have vm := compose_bound zf count (show M.CardinalLessOrEqual I Q m from ⟨f,hf.1⟩)
  have pv := nice_power_bound r cc pool space pow
  exact compose_bound ze (compose_bound ze pv (lift_bound r vm))
    (ZF.exists_inclusionInjection ze _ (hartogs_lower r hm succ))

end
end Erdos739.Prep
