module

public import Erdos739.PrepRounds

@[expose] public section

/-! # The union length is closed under both names -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {ω θ L E B R z b a τ σ p : M.Domain}
  {Z : M.Models ZFC} (O : ProductOrder (pairs Z) ω θ L E B R z)
  (params : Parameters (pairs Z) ω θ L E)
  (first : Certified M B R z b a τ θ θ) (second : Certified M B R z b a σ θ θ)

include O params first second

/-- The limit is the actual union of the lengths. An arbitrary lower
bound in the order could have a longer, undecided tail. -/
theorem limit_decisions (pa : Below_d M B R z p a) :
    ∃ u : State M, ∃ x, u.Code x ∧ u.Valid (pairs Z) ω θ L E ∧ Below_d M B R z x p ∧
      (∃ j, M.mem j u.length) ∧
      Decides B R z b τ x u.length u.length ∧ Decides B R z b σ x u.length u.length := by
  obtain ⟨f,hf,⟨e,ep⟩,next⟩ := rounds O params first second pa
  obtain ⟨u,un,hu,lower⟩ := chain_union O hf params
  have zf := ZFC.models_zf_l Z
  obtain ⟨x,ux⟩ := u.code_exists zf
  have below {i y} (iy : Entry_d M i y f) : Below_d M B R z x y := by
    obtain ⟨s,sy,hs⟩ := O.unpack (hf.1.output_mem_of_pairMember iy) (hf.2.1 i y iy)
    exact O.below ux hu sy hs (lower s ⟨i,y,iy,sy⟩)
  have step (s) (cs : InChain f s) :
      M.mem s.length u.length ∧ Decides B R z b τ x s.length u.length ∧
        Decides B R z b σ x s.length u.length := by
    obtain ⟨i,y,iy,sy⟩ := cs
    obtain ⟨j,t,jt,yt,l,k,yl,tk,lk,dec,dec'⟩ := next i y iy
    obtain ⟨r,rt,_⟩ := O.unpack yt.1 yt.2.1
    have eq := State.Code.length_eq (s := s) sy yl
    have eq' := rt.length_eq tk
    subst l k
    have sub := un.lengths.sub (p := r) ⟨j,t,jt,rt⟩
    exact ⟨sub _ lk,
      (dec.lower O.order zf first.base first.name yt.1 (below jt)).enlarge sub,
      (dec'.lower O.order zf second.base second.name yt.1 (below jt)).enlarge sub⟩
  obtain ⟨s,sp,_⟩ := O.unpack pa.1 pa.2.1
  refine ⟨u,x,ux,hu,below ep,⟨s.length,(step s ⟨e,p,ep,sp⟩).1⟩,?_,?_⟩
  · intro j hj
    obtain ⟨t,ct,ht⟩ := (un.lengths j).mp hj
    exact (step t ct).2.1 j ht
  · intro j hj
    obtain ⟨t,ct,ht⟩ := (un.lengths j).mp hj
    exact (step t ct).2.2 j ht

/-- The first name is guessed at a nonempty coordinate closed under the
second name. This predicate defines an actual dense subset of the cone. -/
set_predicate GuessHit / guessHit_m (B R z b τ σ x) in M :=
  ⟪∃ d A F l D, Pack(x,d,A,F,l,D) ∧ ∃ i ∈ l, (∃ j, j ∈ i) ∧
    (∀ j ∈ i, ∃ c ∈ i, Cell(D,i,j,c) ∧ old_value_sat_l(B,R,z,b,τ,x,j,c)) ∧
    Decides(B,R,z,b,σ,x,i,i)⟫

theorem guess_dense : Dense_d M B R z (GuessHit B R z b τ σ) a := by
  intro x xa
  obtain ⟨u,y,uy,hu,yx,⟨k,hk⟩,dec,dec'⟩ := limit_decisions O params first second xa
  have zf := ZFC.models_zf_l Z
  have ya := below_trans_l O.order first.below.1 yx xa
  let i := u.length
  let I := pairs Z
  obtainₛ f, fn, read := ⟪j ∈ i ↦ c ∈ i | c ∈ i ∧ old_value_sat_l(B,R,z,b,τ,y,j,c)⟫ using I
  case total => exact dec
  case unique => exact fun _ _ _ _ h k => first.unique O.order zf ya h.2 k.2
  obtain ⟨l,lt,il⟩ := (params.limit zf).2.2 i hu.len
  obtain ⟨v,hv,vu,vl,app⟩ := State.extend_guesses zf params hu lt il fn
  obtain ⟨t,vt⟩ := v.code_exists zf
  have ty := O.below vt hv uy hu vu
  refine ⟨t,below_trans_l O.order xa.1 ty yx,_,_,_,_,_,vt,i,vl.symm ▸ il,⟨k,hk⟩,?_,
    dec'.lower O.order zf second.base second.name yx.1 ty⟩
  intro j hj
  obtain ⟨c,hc,old⟩ := dec j hj
  exact ⟨c,hc,(app j c).mpr ((read j c).mpr ⟨hj,hc,old⟩),
    first.lower O.order zf yx.1 ty old⟩

end Erdos739.Prep
