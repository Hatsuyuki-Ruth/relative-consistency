module

public import Erdos739.DirectPreservation

@[expose] public section

/-!
# Lemma 5. Power sets and the preservation implication

For κ at least λ, count names using the Λ-chain condition and GCH
in the ground model. Below λ, distributivity rules out new subsets.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ κ U P V : M.Domain} {G : M.Domain → Prop}

theorem Tower.size (tower : Tower Z d Λ H) (ok : d.Valid Z)
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) (slot : AtStage H α B R) :
    M.CardinalLessOrEqual (pairs Z) B Λ := by
  obtain ⟨_,_,_,O⟩ := tower.has Λ (.inl rfl)
  obtain ⟨γ,s,seq⟩ := tower.seq
  have ⟨v,av,_⟩ := slot
  have sub : M.MemberSubset α Λ := by
    rcases (s α).mp ((seq.2.2 α).mpr ⟨v,av⟩) with al | eq
    · exact hart.1.transitive _ al
    · exact fun x hx => (eq x).mp hx
  exact Prep.restrict_bound (ZFC.models_zf_l Z) (O.inclusion (tower.sound slot) sub)
    (O.final_size ok gch hart)

variable (r : Run M B R z G) (ok : d.Valid r.zfc)
  (hart : M.IsHartogsNumber (pairs r.zfc) Λ d.L)
  (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
  (size : M.CardinalLessOrEqual (pairs r.zfc) B Λ) (cc : Ccc_d M (pairs r.zfc) d.L B R z)
  (dist : Distributive_d (M := M) B R z d.θ)

include ok hart gch size cc

/-- For κ ≥ λ the power-set estimate needs no distributivity.
We bound the new power set by the old one before proving
that cardinals are preserved. -/
theorem large_power_bound (inf : M.IsInfiniteCardinal (pairs r.zfc) d.ω κ)
    (lk : M.MemberSubset d.L κ) (pow : M.IsPowerSetOf P κ)
    {Y : r.N.Domain} (new : r.N.IsPowerSetOf Y (r.j κ)) :
    r.N.CardinalLessOrEqual (pairs r.extZ) Y (r.j P) := by
  have zf := ZFC.models_zf_l r.zfc
  obtain ⟨U,us,pool⟩ := large_families ok gch hart size
  obtain ⟨V,space⟩ := ZF.exists_functionSpace zf (pairs r.zfc) κ U
  have count := Prep.name_count_of_hartogs gch ok.params.omega ok.params.second_infinite
    hart inf lk pow us space
  exact Prep.compose_bound (ZFC.models_zf_l r.extZ) (Prep.nice_power_bound r cc pool space new)
    (Prep.lift_bound r count)

include dist

omit hart gch size cc in
theorem small_power_bound (kl : M.mem κ d.L) (pow : M.IsPowerSetOf P κ)
    {Y : r.N.Domain} (new : r.N.IsPowerSetOf Y (r.j κ)) :
    r.N.MemberSubset Y (r.j P) := by
  have short := (ok.params.lambda.2 _ (ok.params.lambda.1.mem kl)).mp kl
  have dk := distributive_of_injection r.order dist short
  intro T ty
  have sub := (new T).mp ty
  obtain ⟨A,ak,_,eq⟩ := old_subset r dk sub
    (ZF.exists_inclusionInjection (ZFC.models_zf_l r.extZ) (pairs r.extZ) sub)
  exact (r.full P T).mpr ⟨A,(pow A).mpr ak,eq⟩

theorem preserves_gch : r.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) := by
  have zf := ZFC.models_zf_l r.zfc
  have ze := ZFC.models_zf_l r.extZ
  rw [Structure.satisfiesSentence_iff]
  intro ρ
  apply (gch_sat_l (pairs r.extZ) ze.1 ⟨Fin.elim0,ρ⟩).mpr
  intro ω k Y μ hw inf new succ
  have eq := hw.eq_l ze.1 (r.omega ok.params.omega)
  subst ω
  apply ZF.hartogs_power_eq_l (pairs r.extZ) ze new succ
  have old : ∃ κ, M.IsInfiniteCardinal (pairs r.zfc) d.ω κ ∧ r.j κ = k := by
    by_cases ne : k = r.j d.ω
    · exact ⟨d.ω,⟨ZF.omega_cardinal_l (pairs r.zfc) zf ok.params.omega,
        ZF.exists_inclusionInjection zf _ (fun _ => id)⟩,ne.symm⟩
    obtain ⟨κ,hk,_,e⟩ := Prep.uncountable_old r ok.params inf ne
    exact ⟨κ,hk,e⟩
  obtain ⟨κ,hk,rfl⟩ := old
  obtain ⟨P,pow⟩ := ZF.exists_powerSet zf κ
  obtain ⟨m,hm⟩ := ZF.exists_hartogsNumber zf (pairs r.zfc) κ
  obtain ⟨f,hf⟩ := Prep.ground_gch r.zfc gch d.ω κ P m ok.params.omega hk pow hm
  have upper : r.N.CardinalLessOrEqual (pairs r.extZ) Y (r.j P) := by
    by_cases kl : M.mem κ d.L
    · exact ZF.exists_inclusionInjection ze _ (small_power_bound r ok dist kl pow new)
    have lk : M.MemberSubset d.L κ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) ok.params.lambda.1 hk.1.1 with e | lt | gt
      · exact fun _ h => e ▸ h
      · exact hk.1.1.transitive _ lt
      · exact (kl gt).elim
    exact large_power_bound r ok hart gch size cc hk lk pow new
  exact Prep.compose_bound ze (Prep.compose_bound ze upper (Prep.lift_bound r ⟨f,hf.1⟩))
    (ZF.exists_inclusionInjection ze _ (Prep.hartogs_lower r hm succ))

omit size cc in
/-- All the preservation conclusions of Lemma 5 follow from the dense
intersection assertion proved for each stage in FusionRecursion. -/
theorem preservation (tower : Tower r.zfc d Λ H) (slot : AtStage H α B R) (zero : z = d.z) :
    r.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧
    (∀ κ, M.IsCardinal (pairs r.zfc) κ → r.N.IsCardinal (pairs r.extZ) (r.j κ)) ∧
    (∀ κ δ, M.IsCofinality (pairs r.zfc) κ δ →
      r.N.IsCofinality (pairs r.extZ) (r.j κ) (r.j δ)) := by
  subst z
  have cc := tower.chain_condition ok hart gch slot
  have size := tower.size ok hart gch slot
  have covers : Prep.SmallCover r d.ω := small_cover r ok cc dist
  exact ⟨preserves_gch r ok hart gch size cc dist,
    fun _ => Prep.SmallCover.cardinals r ok.params.omega covers,
    fun _ _ => Prep.SmallCover.cofinalities r ok.params.omega covers⟩

end Erdos739.Direct
