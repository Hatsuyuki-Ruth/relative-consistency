module

public import Erdos739.QOrder

@[expose] public section

/-! # The cardinality of Q under GCH -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {Z : M.Models ZFC} {E B R z : M.Domain} (params : Prep.Parameters (pairs Z) ω θ L E)
  (O : Presentation (pairs Z) ω θ L B R z)
include params O

/-- Count all lengths together. Each of the three tables is a subset
of λ × λ of size at most θ, since it fits in the square of its length. -/
theorem Presentation.upper
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    M.CardinalLessOrEqual (pairs Z) B L := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have inf := params.second_infinite
  have self : M.CardinalLessOrEqual I L L := ZF.exists_inclusionInjection zf I (fun _ => id)
  obtain ⟨X, sq⟩ := ZF.exists_cartesianProduct zf I L L
  have xs := ZF.infinite_product_l I zf params.omega inf self self sq
  obtain ⟨Y, ys, cover⟩ := Prep.families params gch xs
  obtain ⟨V, vs, tri⟩ := Prep.bounded_triples params.omega inf ys ys ys
  obtain ⟨W, prod⟩ := ZF.exists_cartesianProduct zf I L V
  have ws := ZF.infinite_product_l I zf params.omega inf self vs prod
  obtainₛ S, ins := ⟪W ∪ {z}⟫
  apply Prep.restrict_bound zf _ (ZF.infinite_insert_l I zf params.omega inf ws ins)
  intro x xb
  apply (ins x).mpr
  by_cases xz : x = z
  · exact .inr xz
  obtain ⟨s, ⟨t, code, data⟩, h⟩ := O.unpack xb xz
  have o := params.lambda.1
  have small := (params.lambda.2 _ (o.mem h.1)).mp h.1
  obtain ⟨F, ss⟩ := ZF.exists_cartesianProduct zf I s.length s.length
  have fs := ZF.infinite_product_l I zf params.omega params.infinite small small ss
  obtain ⟨a, b, c⟩ := h.tables zf o sq (o.transitive _ h.1)
  obtain ⟨u, v, w⟩ := h.tables zf o ss (fun _ => id)
  exact .inl ((prod x).mpr ⟨_, h.1, t, (tri t).mpr
    ⟨_, cover _ a (Prep.restrict_bound zf u fs), _, cover _ b (Prep.restrict_bound zf v fs),
      _, cover _ c (Prep.restrict_bound zf w fs), data⟩, code⟩)

/-- The predecessor of the length maps the positive conditions onto λ. -/
theorem Presentation.lower : M.CardinalLessOrEqual (pairs Z) L B := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ X, pos := ⟪x ∈ B | x ≠ z⟫
  obtainₛ f, fn, read := ⟪x ∈ X ↦ i ∈ L | ∃ ρ A P D,
    Pack(x,ρ,A,P,D) ∧ Formula.satisfies_isSuccessor_iff(ρ,i)⟫ using I
  case total =>
    intro x hx
    obtain ⟨s, code, h⟩ := O.unpack ((pos x).mp hx).1 ((pos x).mp hx).2
    obtain ⟨i, succ⟩ := h.2.1
    exact ⟨i, _, _, _, _, code, succ⟩
  case unique =>
    rintro x hx i j ⟨r,A,P,D,c,s⟩ ⟨t,F,H,G,d,u⟩
    obtain ⟨q,k,h⟩ := O.unpack ((pos x).mp hx).1 ((pos x).mp hx).2
    have e := State.Code.unique (p := ⟨r,A,P,D⟩) c k
    have rl : M.mem r L := (show r = q.length from congrArg State.length e).symm ▸ h.1
    have eq := State.Code.unique (p := ⟨r,A,P,D⟩) (q := ⟨t,F,H,G⟩) c d
    have rt : r = t := congrArg State.length eq
    subst t
    rcases (u i).mp s.predecessor_mem with ij | eq
    · rcases (s j).mp u.predecessor_mem with ji | eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP zf) i
          (((params.lambda.1.mem rl).mem s.predecessor_mem).transitive j ji i ij)).elim
      · exact (Z.1.eq_of_same_members j i eq).symm
    · exact Z.1.eq_of_same_members i j eq
  case bound =>
    rintro x i hx ⟨r,A,P,D,c,s⟩
    obtain ⟨q,k,h⟩ := O.unpack ((pos x).mp hx).1 ((pos x).mp hx).2
    have eq := State.Code.unique (p := ⟨r,A,P,D⟩) c k
    have rl : M.mem r L := (show r = q.length from congrArg State.length eq).symm ▸ h.1
    exact params.lambda.1.transitive _ rl i s.predecessor_mem
  apply Prep.compose_bound zf (ZFC.surjection_bound_l I Z fn _)
    (ZF.exists_inclusionInjection zf I (fun x hx => ((pos x).mp hx).1))
  intro i il
  obtain ⟨ρ, s⟩ := KP.exists_successor (ZF.modelsKP zf) i
  obtain ⟨p,h,eq⟩ := blank I ω θ zf (succ_lt zf (length_limit params) il s) s
  obtain ⟨x,c⟩ := p.code_exists zf
  have hx := (pos x).mpr (O.pack c h)
  exact ⟨x, hx, (read x i).mpr ⟨hx, _, _, _, _, c, eq.symm ▸ s⟩⟩

theorem Presentation.size (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    M.Equinumerous (pairs Z) B L :=
  ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l Z) (pairs Z)
    (O.upper params gch) (O.lower params)

end Erdos739.Q
