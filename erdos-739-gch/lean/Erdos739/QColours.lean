module

public import Erdos739.QPrefix
public import YesMetaZFC.SetTheory.Descriptive.Game.GameShift

@[expose] public section

/-!
# The colour conditions of Lemma 3

All bounds and quantifiers refer to the model's own ω. In particular
"infinitely many" is unboundedness in that ω, including in nonstandard
models. The cut in the predicates need not be the full domain of f.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Omits / omits_m[𝒞] (ω E f α U) in M using I :=
  ⟪∀ n ∈ ω, ∃ c ∈ ω, n ∈ c ∧ ¬ c ∈ E ∧ ∀ x ∈ U, x ∈ α → ¬ pairIn(x,c,f)⟫

set_predicate FiniteImage / finiteImage_m[𝒞] (ω f α U) in M using I :=
  ⟪∃ n ∈ ω, ∀ x ∈ U, x ∈ α → ∀ c, pairIn(x,c,f) → c ∈ n⟫

set_predicate OmitsTests / omitsTests_m[𝒞] (ω E f α A D) in M using I :=
  ⟪∀ y U, Test(A,D,y,U) → Omits(ω,E,f,α,U)⟫

set_predicate FiniteTests / finiteTests_m[𝒞] (ω f α A D) in M using I :=
  ⟪∀ y U, Test(A,D,y,U) → FiniteImage(ω,f,α,U)⟫

set_predicate OmitsRecords / omitsRecords_m[𝒞] (ω E f α D) in M using I :=
  ⟪∀ η ∈ α, ∀ V, Row(D,η,V) → Omits(ω,E,f,α,V)⟫

end

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E f α β : M.Domain}

theorem odd_above (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
    {n} (nw : M.mem n ω) : ∃ c, M.mem c ω ∧ M.mem n c ∧ ¬ M.mem c E := by
  obtain ⟨m, sm, mw⟩ := params.omega.1.2 n nw
  by_cases even : M.mem m E
  · obtain ⟨c, sc, cw⟩ := params.omega.1.2 m mw
    exact ⟨c, cw, (sc n).mpr (.inl sm.predecessor_mem), fun ce =>
      (Descriptive.gm_even_successor_l I Z params.omega mw sc).mp ((params.even c).mp ce).2
        ((params.even m).mp even).2⟩
  · exact ⟨m, mw, sm.predecessor_mem, even⟩

/-- The omission predicate says exactly that the set of missed odd colours
is internally infinite. -/
theorem omits_iff_infinite (Z : M.Models ZF) (hw : M.IsOmega ω) {X}
    (read : ∀ c, M.mem c X ↔ M.mem c ω ∧ ¬ M.mem c E ∧
      ∀ x, M.mem x U → M.mem x α → ¬ M.PairMember I x c f) :
    Omits I ω E f α U ↔ ¬ Finite_d I ω X := by
  have k := ZF.modelsKP Z
  have ow := hw.isOrdinal k
  have sub : M.MemberSubset X ω := fun c h => ((read c).mp h).1
  rw [Combinatorics.fe_fin_iff_bound_l I Z hw sub]
  constructor
  · rintro h ⟨n,nw,bound⟩
    obtain ⟨c,cw,nc,odd,miss⟩ := h n nw
    exact KP.mem_irrefl_d k n ((ow.mem nw).transitive c
      (bound c ((read c).mpr ⟨cw,odd,miss⟩)) n nc)
  · intro h n nw
    apply Classical.byContradiction
    intro none
    obtain ⟨s, sn, sw⟩ := hw.1.2 n nw
    apply h
    refine ⟨s, sw, fun c cx => ?_⟩
    obtain ⟨cw,odd,miss⟩ := (read c).mp cx
    rcases ow.compare_eq_l Z.1 cw nw with eq | cn | nc
    · exact eq.symm ▸ sn.predecessor_mem
    · exact (sn c).mpr (.inl cn)
    · exact (none ⟨c,cw,nc,odd,miss⟩).elim

theorem FiniteImage.omits (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
    (h : FiniteImage I ω f α U) : Omits I ω E f α U := by
  obtain ⟨b,bw,bd⟩ := h
  intro n nw
  have k := ZF.modelsKP Z
  have lim := params.omega.isLimitOrdinal k
  obtain ⟨m,mw,nm,bm⟩ := larger Z lim nw bw
  obtain ⟨c,cw,mc,odd⟩ := odd_above Z params mw
  have oc := lim.1.mem cw
  exact ⟨c,cw,oc.transitive m mc n nm,odd,fun x xu xa xc =>
    KP.mem_irrefl_d k c (oc.transitive b (oc.transitive m mc b bm) c (bd x xu xa c xc))⟩

theorem FiniteTests.omits (Z : M.Models ZF) (params : Prep.Parameters I ω θ L E)
    (h : FiniteTests I ω f α A D) : OmitsTests I ω E f α A D :=
  fun y U u => (h y U u).omits Z params

theorem Omits.transfer (h : Omits I ω E f α U)
    (cover : ∀ x, M.mem x V → M.mem x β → ∀ c, M.PairMember I x c f →
      ∃ a, M.mem a U ∧ M.mem a α ∧ M.PairMember I a c f) : Omits I ω E f β V := by
  intro n nw
  obtain ⟨c,cw,nc,odd,miss⟩ := h n nw
  refine ⟨c,cw,nc,odd,fun x xv xb xc => ?_⟩
  obtain ⟨a,au,aa,ac⟩ := cover x xv xb c xc
  exact miss a au aa ac

theorem Omits.successor (Z : M.Models ZF) (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I f α ω) (h : Omits I ω E f β U)
    (ba : M.mem β α) (s : M.SuccessorOf δ β) : Omits I ω E f δ U := by
  intro n nw
  obtain ⟨v,vw,bv⟩ := fn.2.2 β ba
  have k := ZF.modelsKP Z
  have lim := hw.isLimitOrdinal k
  obtain ⟨m,mw,nm,vm⟩ := larger Z lim nw vw
  obtain ⟨c,cw,mc,odd,miss⟩ := h m mw
  have oc := lim.1.mem cw
  refine ⟨c,cw,oc.transitive m mc n nm,odd,fun a au ad ac => ?_⟩
  rcases (s a).mp ad with ab | eq
  · exact miss a au ab ac
  · have same := Z.1.eq_of_same_members a β eq
    subst a
    exact KP.mem_irrefl_d k c (fn.1.2 β v c bv ac ▸ oc.transitive m mc v vm)

end Erdos739.Q
