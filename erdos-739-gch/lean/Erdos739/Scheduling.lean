module

public import Erdos739.Profiles

@[expose] public section

/-!
# Scheduling in Section 6

Use two applications of an internal injection θ × θ → θ to code the
profile entry, answer and constant request code. A guess at a nonzero
stage specifies at most one request code and one pair of prefixes.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

set_predicate Packed / packed_m[𝒞] (J x y c) in M using I :=
  ⟪∃ p, OrderedPairConvention.Interpretation.satisfies_code_iff(p,x,y) ∧ pairIn(p,c,J)⟫

set_predicate Digit / digit_m[𝒞] (J f u k j c) in M using I :=
  ⟪∃ x y v, pairIn(j,x,f) ∧ pairIn(j,y,u) ∧ Packed(J,x,y,v) ∧ Packed(J,v,k,c)⟫

set_predicate Scheduled / scheduled_m[𝒞] (J H i f u k) in M using I :=
  ⟪∃ w, pairIn(i,w,H) ∧ ∀ j ∈ i, ∃ c, pairIn(j,c,w) ∧ Digit(J,f,u,k,j,c)⟫

end

variable {I : 𝒞.Interpretation M} {θ J H i f g u v k l E : M.Domain}

def Pairing (I : 𝒞.Interpretation M) (θ J : M.Domain) : Prop :=
  ∃ P, M.IsCartesianProduct I P θ θ ∧ M.IsSetInjectionFromTo I J P θ

theorem pairing_exists (zf : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω)
    (ht : M.IsInfiniteCardinal I ω θ) : ∃ J, Pairing I θ J := by
  obtain ⟨P, prod⟩ := ZF.exists_cartesianProduct zf I θ θ
  have mult := ZF.infiniteCardinal_selfMultiplication zf I hw (ZF.omega_cardinal_l I zf hw) ht
  have size : M.IsCardinalOf I θ θ := ⟨ht.1, Structure.Equinumerous.refl zf I θ⟩
  obtain ⟨J, inj⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication zf I size prod mult
  exact ⟨J, P, prod, inj⟩

namespace Pairing
variable {x y a b c d j : M.Domain}

theorem pack (h : Pairing I θ J) (hx : M.mem x θ) (hy : M.mem y θ) :
    ∃ c, M.mem c θ ∧ Packed I J x y c := by
  obtain ⟨P, prod, inj⟩ := h
  obtain ⟨p, code⟩ := I.total x y
  obtain ⟨c, ct, pc⟩ := inj.1.2.2 p ((prod p).mpr ⟨x, hx, y, hy, code⟩)
  exact ⟨c, ct, p, code, pc⟩

theorem unique (h : Pairing I θ J) (hc : Packed I J x y c) (hd : Packed I J x y d) :
    c = d := by
  obtain ⟨_, _, inj⟩ := h
  obtain ⟨p, hp, pc⟩ := hc
  obtain ⟨_, hq, qd⟩ := hd
  exact inj.1.1.2 p c d pc ((I.unique hq hp) ▸ qd)

theorem decode (h : Pairing I θ J) (hc : Packed I J x y c) (hd : Packed I J a b c) :
    x = a ∧ y = b := by
  obtain ⟨_, _, inj⟩ := h
  obtain ⟨p, hp, pc⟩ := hc
  obtain ⟨q, hq, qc⟩ := hd
  exact I.injective hp ((inj.2 q p c qc pc) ▸ hq)

theorem digit_unique (h : Pairing I θ J) (hf : M.IsSetFunction I f) (hu : M.IsSetFunction I u)
    (hc : Digit I J f u k j c) (hd : Digit I J f u k j d) : c = d := by
  obtain ⟨x, y, s, fx, uy, xy, sc⟩ := hc
  obtain ⟨x', y', t, fx', uy', xy', td⟩ := hd
  have ex := hf.2 j x x' fx fx'
  have ey := hu.2 j y y' uy uy'
  subst x' y'
  exact h.unique sc ((h.unique xy' xy) ▸ td)

/-- Construct the whole coded sequence as a set in the prepared model. -/
theorem encode (zf : M.Models ZF) (h : Pairing I θ J) (sub : M.MemberSubset E θ)
    (hf : M.IsSetFunctionFromTo I f θ E) (hu : M.IsSetFunctionFromTo I u θ θ)
    (hk : M.mem k θ) :
    ∃ t, M.IsSetFunctionFromTo I t θ θ ∧
      ∀ j c, M.PairMember I j c t ↔ M.mem j θ ∧ Digit I J f u k j c := by
  obtainₛ t, fn, read := ⟪j ∈ θ ↦ c ∈ θ | Digit(J,f,u,k,j,c)⟫ using I
  case total =>
    intro j jt
    obtain ⟨x, xe, jx⟩ := hf.2.2 j jt
    obtain ⟨y, yt, jy⟩ := hu.2.2 j jt
    obtain ⟨s, st, xy⟩ := h.pack (sub x xe) yt
    obtain ⟨c, _, sk⟩ := h.pack st hk
    exact ⟨c, x, y, s, jx, jy, xy, sk⟩
  case unique =>
    exact fun _ _ _ _ => h.digit_unique hf.1 hu.1
  case bound =>
    rintro j c _ ⟨_, _, _, _, _, _, p, _, pc⟩
    obtain ⟨_, _, inj⟩ := h
    exact inj.1.output_mem_of_pairMember pc
  exact ⟨t, fn, read⟩

end Pairing

/-- Each combination of a full history and a request code has a slot strictly after d. -/
theorem schedule_after (zf : M.Models ZF) (lim : M.IsLimitOrdinal θ)
    (diamond : FunctionalDiamond I H θ) (pairing : Pairing I θ J) (sub : M.MemberSubset E θ)
    (hf : M.IsSetFunctionFromTo I f θ E) (hu : M.IsSetFunctionFromTo I u θ θ)
    (hk : M.mem k θ) {d} (dt : M.mem d θ) :
    ∃ i, M.mem i θ ∧ M.mem d i ∧ Scheduled I J H i f u k := by
  obtain ⟨t, fn, read⟩ := pairing.encode zf sub hf hu hk
  obtain ⟨i, it, di, w, iw, cut⟩ := diamond.after zf lim dt fn
  refine ⟨i, it, di, w, iw, fun j ji => ?_⟩
  obtain ⟨c, _, jc⟩ := fn.2.2 j (lim.1.transitive i it j ji)
  exact ⟨c, (cut.2 j c).mpr ⟨ji, jc⟩, ((read j c).mp jc).2⟩

/-- The guessed prefixes are unique. Restricting the answer prefix further
to the visible labels of π therefore also specifies a unique history. -/
theorem schedule_unique (diamond : FunctionalDiamond I H θ) (pairing : Pairing I θ J)
    (hf : M.IsSetFunctionFromTo I f θ E) (hg : M.IsSetFunctionFromTo I g θ E)
    (hu : M.IsSetFunctionFromTo I u θ θ) (hv : M.IsSetFunctionFromTo I v θ θ)
    {d} (di : M.mem d i) (one : Scheduled I J H i f u k) (two : Scheduled I J H i g v l) :
    k = l ∧ AgreeBelow I f g i ∧ AgreeBelow I u v i := by
  obtain ⟨w, iw, one⟩ := one
  obtain ⟨w', iw', two⟩ := two
  have same := diamond.1.2 i w w' iw iw'
  subst w'
  have read j (ji : M.mem j i) : k = l ∧ AgreeAt I f g j ∧ AgreeAt I u v j := by
    obtain ⟨c, jc, x, y, s, jx, jy, xy, sk⟩ := one j ji
    obtain ⟨c', jc', a, b, t, ja, jb, ab, tl⟩ := two j ji
    have cc := (diamond.2.2.1 i w iw).1.2 j c c' jc jc'
    subst c'
    obtain ⟨rfl, eq⟩ := pairing.decode sk tl
    obtain ⟨rfl, rfl⟩ := pairing.decode xy ab
    exact ⟨eq, AgreeAt.of_common hf hg jx ja, AgreeAt.of_common hu hv jy jb⟩
  exact ⟨(read d di).1, fun j ji => (read j ji).2.1, fun j ji => (read j ji).2.2⟩

end Erdos739
