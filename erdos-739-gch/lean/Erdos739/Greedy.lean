module

public import Erdos739.Ladders
public import YesMetaZFC.SetTheory.Card.FiniteImage

@[expose] public section

/-!
# Greedy colouring along an internal ordinal

This uses YesMetaZFC's bounded transfinite recursion, with a cardinal bound
on the earlier neighbours at each vertex. No external induction on the
ordinals of the model is used.
-/

namespace Erdos739
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

/-- Having fewer than θ earlier neighbours, with a possibly different bound
at every vertex. Vertices not in the subgraph have no neighbours. -/
set_predicate SmallEarlier / smallEarlier_m[𝒞] (L D θ) in M using I :=
  ⟪∀ y ∈ L, ∃ B, (∀ x, x ∈ B ↔ x ∈ y ∧ pairIn(x,y,D)) ∧
    ∃ i ∈ θ, embedsInto(B,i)⟫

set_predicate Available / available_m[𝒞] (D y h c) in M using I :=
  ⟪∀ x ∈ y, pairIn(x,y,D) → ¬ pairIn(x,c,h)⟫

set_predicate GreedyStep / greedyStep_m[𝒞] (D θ h c) in M using I :=
  ⟪c ∈ θ ∧ ∃ y, Formula.satisfies_isDomain_iff(y,h) ∧ Available(D,y,h,c) ∧
    ∀ a ∈ c, ¬ Available(D,y,h,a)⟫

end

variable {I : 𝒞.Interpretation M} {L W D θ y h : M.Domain}

/-- If no colour were free, the restriction of the history would map a small
set onto the entire palette θ. -/
private theorem free_colour (Z : M.Models ZF) (card : M.IsCardinal I θ)
    (small : SmallEarlier I L D θ) (hy : M.mem y L)
    (fn : M.IsSetFunctionFromTo I h y θ) :
    ∃ c, M.mem c θ ∧ Available I D y h c := by
  obtain ⟨B, row, i, it, bound⟩ := small y hy
  obtain ⟨r, hr⟩ := ZF.exists_restriction Z I h B
  have rf := hr.isSetFunctionFromTo fn (fun x hx => ((row x).mp hx).1)
  apply Classical.byContradiction
  intro no
  apply ZF.cardinal_not_le_member_l I Z card it
  apply ZF.ordinal_image_bound_l I Z (card.1.mem it) bound rf
  intro c ct
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨c, ct, fun x xy edge xc => ?_⟩
  have xb := (row x).mpr ⟨xy, edge⟩
  exact miss ⟨x, xb, (hr.2 x c).mpr ⟨xb, xc⟩⟩

/-- Construct the least available colour operation as an internal formula.
The relation D need only be queried at ordered pairs x < y. -/
theorem greedy_map (Z : M.Models ZF) (o : M.IsOrdinal L) (card : M.IsCardinal I θ)
    (small : SmallEarlier I L D θ) :
    ∃ f, M.IsSetFunctionFromTo I f L θ ∧
      ∀ x y, M.mem x y → M.PairMember I x y D → ¬ SameValue I f x y := by
  let op : BinarySchema 2 :=
    {code := closedₛ (greedyStep_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest)}
  let env := (⟨fun _ => D, fun _ => D⟩ : Env M 1).push θ
  have read r c : op.denote env r c ↔ GreedyStep I D θ r c := readₛ greedyStep_sat_l I ..
  have total : M.IsClassFunctionOnSequencesInBelow I (op.denote env) L θ := by
    rintro r ⟨_, v, vl, _, fn⟩
    obtain ⟨c, ct, free⟩ := free_colour Z card small vl fn
    obtainₛ S, spec := ⟪a ∈ θ | Available(D,v,r,a)⟫ using I
    obtain ⟨m, ms, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      (show ∃ a, M.mem a S from ⟨c, (spec c).mpr ⟨ct, free⟩⟩)
    obtain ⟨mt, ok⟩ := (spec m).mp ms
    have min a (am : M.mem a m) (good : Available I D v r a) :=
      least a ((spec a).mpr ⟨card.1.transitive m mt a am, good⟩) am
    refine ⟨m, (read r m).mpr ⟨mt, v, fn.2.1, ok, min⟩, fun a ha => ?_⟩
    obtain ⟨at', u, dom, av, minimal⟩ := (read r a).mp ha
    have eq := dom.eq Z.1 fn.2.1
    subst u
    rcases card.1.compare_eq_l Z.1 at' mt with e | am | ma
    · exact e
    · exact (min a am av).elim
    · exact (minimal m ma ok).elim
  obtain ⟨f, hf, step⟩ := ZF.recursiveSequenceIn_exists Z I env op o o (.inl rfl)
    total (fun r c _ hc => ((read r c).mp hc).1)
  refine ⟨f, hf.2, ?_⟩
  rintro x v xv edge ⟨c, xc, vc⟩
  have vl := hf.2.input_mem_of_pairMember vc
  obtain ⟨r, rest, chosen⟩ := step v vl c vc
  obtain ⟨_, w, dom, av, _⟩ := (read r c).mp chosen
  have eq := dom.eq Z.1 (rest.isDomainOf hf.2.2.1 (o.transitive v vl))
  subst w
  exact av x xv edge ((rest.2 x c).mpr ⟨xv, xc⟩)

/-- Greedy colouring on the ambient ordinal followed by restriction to W. -/
theorem greedy_colourable (Z : M.Models ZF) (o : M.IsOrdinal L) (card : M.IsCardinal I θ)
    (small : SmallEarlier I L D θ) (graph : Graph I W D) (sub : M.MemberSubset W L) :
    Colourable I W D θ := by
  obtain ⟨f, hf, sep⟩ := greedy_map Z o card small
  obtain ⟨r, rest⟩ := ZF.exists_restriction Z I f W
  refine ⟨r, rest.isSetFunctionFromTo hf sub, ?_⟩
  intro a b c edge ac bc
  obtain ⟨aw, bw⟩ := graph.2.1 a b edge
  have eq : SameValue I f a b :=
    ⟨c, ((rest.2 a c).mp ac).2, ((rest.2 b c).mp bc).2⟩
  rcases o.compare_eq_l Z.1 (sub a aw) (sub b bw) with e | ab | ba
  · exact graph.2.2.1 b (e ▸ edge)
  · exact sep a b ab edge eq
  · exact sep b a ba (graph.2.2.2 a b edge) eq.symm

end Erdos739
