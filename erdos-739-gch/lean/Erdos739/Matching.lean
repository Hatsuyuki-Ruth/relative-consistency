module

public import Erdos739.Requests

@[expose] public section

/-!
# The last step of Section 7

The right branch shows that the request is positive. The left alternative alone forces
a monochromatic edge. No common extension of the two is required.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {B R z b τ L θ E Z J H T S start : M.Domain}

/-- The right-hand profile agrees with the requested prefix through d,
while its map answers agree with the left-hand answers strictly before d. -/
theorem witness_right {req : Request M} {a g u v d k slots y p : M.Domain}
    (al : M.mem a L) (ag : M.PairMember I a g Z)
    (rd : req.d = d) (rk : req.k = k) (pref : Through I req.s g d)
    (cut : M.IsRestrictionOf I req.w u d) (agree : AgreeBelow I u v d)
    (value : Nentry_d B R z b τ y k p) (entries : Entries I B R z b slots g v y p) :
    req.Witness I B R z b τ Z L slots y p := by
  refine ⟨rk.symm ▸ value, ⟨a, g, al, ag, rd.symm ▸ pref, fun j F σ slot =>
    (entries j F σ slot).1⟩, ?_⟩
  intro j F σ slot _ c wc
  obtain ⟨jd, uc⟩ := (cut.2 j c).mp wc
  exact (entries j F σ slot).2 c ((agree j jd c).mp uc)

/-- A monochromatic edge under the common ladder and realization hypotheses. -/
theorem alternatives_hit (zf : M.Models ZF) (order : Cond_order_d M B R z)
    (lim : M.IsLimitOrdinal θ) (sub : M.MemberSubset E θ)
    (profiles : Profiles I Z L θ E) (diamond : FunctionalDiamond I H θ)
    (pairing : Pairing I θ J) (sb : M.mem start B)
    (alts : Alternatives I B R z b τ T S Z L θ J H start) :
    ∃ p, Below_d M B R z p start ∧ Collision B R z T b τ p := by
  obtain ⟨root, γ, y, slots, tags, K, U, base, bound, colours, answers, realize⟩ := alts
  obtain ⟨a, al, a', bl, _, f, g, u, v, k, af, bg, au, bv, ak, bk, d, dt, split, agree⟩ :=
    profiles.2.2 K U colours answers
  have fn := answers.row au
  obtain ⟨req, valid, eligible, rd, rk, pref, cut⟩ :=
    matched_request zf lim.1 bl bg fn (colours.output_mem_of_pairMember ak) dt split
  have positive : ∃ code, M.mem code θ ∧ req.Tagged I tags code := by
    apply Classical.byContradiction
    intro neg
    obtain ⟨q, qr, label, value, entries, _⟩ := realize a' bl g v k bg bv bk
    have witness := witness_right bl bg rd rk pref cut agree value entries
    exact KP.mem_irrefl_d (ZF.modelsKP zf) γ
      (bound req valid neg q qr y γ label witness)
  obtain ⟨code, ct, tag⟩ := positive
  obtain ⟨i, it, di, guessed⟩ :=
    schedule_after zf lim diamond pairing sub (Rows.row profiles.1 af) fn ct valid.1
  obtain ⟨p, pr, _, final, _, selected⟩ := realize a al f u k af au ak
  obtain ⟨t, edge, earlier⟩ := selected req valid eligible code ct tag i it di guessed
  exact ⟨p, below_trans_l order sb pr base, t, y, edge, k, rk ▸ earlier, final⟩

/-- The construction of Sections 5–7, starting below an
arbitrary condition from which no monochromatic edge can yet be forced.
J is any fixed ground injection coding pairs of ordinals below θ. -/
def BuildAlternatives (I : 𝒞.Interpretation M)
    (B R z L θ T S Z H J : M.Domain) : Prop :=
  ∀ b p τ, M.mem b B → M.mem p B → MapName M B R z L θ b p τ →
    ∀ start, Below_d M B R z start b → Below_d M B R z start p →
    Neg_d M B R z (Collision B R z T b τ) start →
    Alternatives I B R z b τ T S Z L θ J H start

theorem hitDensity_of_alternatives (zf : M.Models ZF) (order : Cond_order_d M B R z)
    {ω} (hw : M.IsOmega ω) (ht : M.IsHartogsNumber I θ ω) (sub : M.MemberSubset E ω)
    (profiles : Profiles I Z L θ E) (diamond : FunctionalDiamond I H θ)
    (build : ∀ J, Pairing I θ J → BuildAlternatives I B R z L θ T S Z H J) :
    HitDensity M B R z L θ T := by
  have wt := mem_hartogs zf (hw.isOrdinal (ZF.modelsKP zf)) ht
  have wsub := ht.1.transitive ω wt
  have inf : M.IsInfiniteCardinal I ω θ :=
    ⟨ht.isCardinal zf I, ZF.exists_inclusionInjection zf I wsub⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf I hw (ZF.omega_cardinal_l I zf hw) inf
  obtain ⟨J, pair⟩ := pairing_exists zf hw inf
  intro b p τ hb hp name q qb qp s sq
  apply Classical.byContradiction
  intro no
  have neg : Neg_d M B R z (Collision B R z T b τ) s :=
    fun t ts h => no ⟨t, ts, h⟩
  have alts := build J pair b p τ hb hp name s
    (below_trans_l order hb sq qb) (below_trans_l order hp sq qp) neg
  exact no (alternatives_hit zf order lim (fun x hx => wsub x (sub x hx))
    profiles diamond pair sq.1 alts)

end Erdos739.Forcing
