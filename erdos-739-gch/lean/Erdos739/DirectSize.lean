module

public import Erdos739.LemmaFour

@[expose] public section

/-! # Lemma 5. Size of the direct orders under GCH -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ κ X : M.Domain}
  (ok : d.Valid Z) (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

include ok gch

/-- All possible columns at all lengths fit in one family of size λ. -/
theorem column_pool :
    ∃ Y, M.CardinalLessOrEqual (pairs Z) Y d.L ∧ ∀ ρ, M.mem ρ d.L →
      ∀ f, M.IsSetFunctionFromTo (pairs Z) f ρ d.ω → M.mem f Y := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have h := ok.params
  obtain ⟨P,sq⟩ := ZF.exists_cartesianProduct zf I d.L d.ω
  have self : M.CardinalLessOrEqual I d.L d.L := ZF.exists_inclusionInjection zf I (fun _ => id)
  have size := ZF.infinite_product_l I zf h.omega h.second_infinite self h.second_infinite.2 sq
  obtain ⟨Y,ys,cover⟩ := Prep.families h gch size
  refine ⟨Y,ys,fun ρ rl f fn => cover f ?_ ?_⟩
  · intro t tf
    obtain ⟨x,c,pair⟩ := fn.1.1 t tf
    have xc : Entry_d M x c f := ⟨t,pair,tf⟩
    exact (sq t).mpr ⟨x,h.lambda.1.transitive ρ rl _ (fn.input_mem_of_pairMember xc),
      c,fn.output_mem_of_pairMember xc,pair⟩
  · exact Prep.compose_bound zf (Prep.function_bound fn.1 (fun _ _ => fn.input_mem_of_pairMember))
      ((h.lambda.2 _ (h.lambda.1.mem rl)).mp rl)

/-- At either cardinal bound count the graph code, support and table.
Each table has at most θ entries. -/
private theorem size_of_families (O : Stage (pairs Z) d H α B R)
    (inf : M.IsInfiniteCardinal (pairs Z) d.ω κ)
    (lk : M.CardinalLessOrEqual (pairs Z) d.L κ) (ak : M.CardinalLessOrEqual (pairs Z) α κ)
    (pool : ∀ {X}, M.CardinalLessOrEqual (pairs Z) X κ →
      ∃ U, M.CardinalLessOrEqual (pairs Z) U κ ∧ ∀ s, M.MemberSubset s X →
        M.CardinalLessOrEqual (pairs Z) s d.θ → M.mem s U) :
    M.CardinalLessOrEqual (pairs Z) B κ := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have h := ok.params
  obtain ⟨C,S,w,P⟩ := Q.order_exists zf I d.ω d.θ h.lambda.1
  have cs := Prep.compose_bound zf (P.upper h gch) lk
  obtain ⟨Y,ys,cols⟩ := column_pool ok gch
  obtain ⟨V,prod⟩ := ZF.exists_cartesianProduct zf I α Y
  have vs := ZF.infinite_product_l I zf h.omega inf ak (Prep.compose_bound zf ys lk) prod
  obtain ⟨D,ds,sups⟩ := pool ak
  obtain ⟨A,asize,tabs⟩ := pool vs
  obtain ⟨U,us,tri⟩ := Prep.bounded_triples h.omega inf cs ds asize
  obtainₛ W, ins := ⟪U ∪ {d.z}⟫
  apply Prep.restrict_bound zf _ (ZF.infinite_insert_l I zf h.omega inf us ins)
  intro x xb
  apply (ins x).mpr
  by_cases xn : x = d.z
  · exact .inr xn
  obtain ⟨p,⟨a,code,pa⟩,hp⟩ := O.unpack xb xn
  have ts := Prep.compose_bound zf (Prep.function_bound hp.family.1
    (fun i f hf => (hp.family.2.1 i).mpr ⟨f,hf⟩)) hp.small
  refine .inl ((tri x).mpr ⟨a,(P.pack pa hp.graph).1,_,sups _ hp.sub hp.small,
    _,tabs _ ?_ ts,code⟩)
  intro t ht
  obtain ⟨i,f,pair⟩ := hp.family.1.1 t ht
  have hf : Entry_d M i f p.table := ⟨t,pair,ht⟩
  exact (prod t).mpr ⟨i,hp.idx hf,f,cols _ hp.graph.1 _ (hp.family.2.2 i f hf).1,pair⟩

theorem Stage.early_size (O : Stage (pairs Z) d H α B R)
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L) (al : M.mem α Λ) :
    M.CardinalLessOrEqual (pairs Z) B d.L := by
  have zf := ZFC.models_zf_l Z
  exact size_of_families ok gch O ok.params.second_infinite
    (ZF.exists_inclusionInjection zf (pairs Z) (fun _ => id))
    ((hart.2 _ (hart.1.mem al)).mp al) (Prep.families ok.params gch)

omit gch in
theorem successor_sizes (hart : M.IsHartogsNumber (pairs Z) Λ d.L) :
    M.mem d.L Λ ∧ M.IsInfiniteCardinal (pairs Z) d.ω Λ ∧ M.IsRegularCardinal (pairs Z) Λ := by
  have zf := ZFC.models_zf_l Z
  have lt := mem_hartogs zf ok.params.lambda.1 hart
  have small := ZF.exists_inclusionInjection zf (pairs Z) (hart.1.transitive _ lt)
  exact ⟨lt,⟨hart.isCardinal zf _,Prep.compose_bound zf ok.params.second_infinite.2 small⟩,
    ZFC.hartogs_regular_l (pairs Z) Z ok.params.omega ok.params.second_infinite hart⟩

theorem large_families (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
    (hx : M.CardinalLessOrEqual (pairs Z) X Λ) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) U Λ ∧ ∀ s, M.MemberSubset s X →
      M.CardinalLessOrEqual (pairs Z) s d.L → M.mem s U := by
  obtain ⟨lt,inf,reg⟩ := successor_sizes ok hart
  apply Prep.small_subsets ok.params.omega inf hart reg lt _ hx
  intro P pow
  obtain ⟨f,bij⟩ := Prep.ground_gch Z gch d.ω d.L P Λ ok.params.omega
    ok.params.second_infinite pow hart
  exact ⟨f,bij.1⟩

theorem Stage.final_size (O : Stage (pairs Z) d H Λ B R)
    (hart : M.IsHartogsNumber (pairs Z) Λ d.L) : M.CardinalLessOrEqual (pairs Z) B Λ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨lt,inf,_⟩ := successor_sizes ok hart
  apply size_of_families ok gch O inf
    (ZF.exists_inclusionInjection zf (pairs Z) (hart.1.transitive _ lt))
    (ZF.exists_inclusionInjection zf (pairs Z) (fun _ => id))
  intro X hx
  obtain ⟨U,us,cover⟩ := large_families ok gch hart hx
  have tl := mem_hartogs zf ok.params.theta.1 ok.params.lambda
  have sub := ZF.exists_inclusionInjection zf (pairs Z) (ok.params.lambda.1.transitive _ tl)
  exact ⟨U,us,fun s sx small => cover s sx (Prep.compose_bound zf small sub)⟩

end Erdos739.Direct
