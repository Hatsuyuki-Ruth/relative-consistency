module

public import Erdos739.DirectChainCondition

@[expose] public section

/-!
# Small sets, cardinals and cofinalities in Lemma 5

We assume that any θ internal dense open sets have dense intersection.
Reindexing gives the same for any smaller family. The chain condition
has already been proved for every stage.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {G : M.Domain → Prop} {Λ X : M.Domain}

/-- Pull a dense family along an injection. Extra rows impose no
restriction, even for the empty family. -/
theorem distributive_of_injection {Z : M.Models ZFC}
    (ord : Cond_order_d M B R z) (dist : Distributive_d (M := M) B R z β)
    (small : M.CardinalLessOrEqual (pairs Z) α β) :
    Distributive_d (M := M) B R z α := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨f,hf⟩ := small
  intro H p dense lower pb pn
  obtainₛ U, both := ⟪β ∪ B⟫
  obtainₛ K, _rel, read := ⟪i, q ∈ U | ∀ j ∈ α, entry_sat_l(j,i,f) → entry_sat_l(j,q,H)⟫
    using (pairs Z)
  have hd : ∀ i, M.mem i β → Dense_d M B R z (fun q => Entry_d M i q K) p := by
    intro i ib v vp
    by_cases h : ∃ j, Entry_d M j i f
    · obtain ⟨j,ji⟩ := h
      obtain ⟨q,qv,jq⟩ := dense j (hf.1.input_mem_of_pairMember ji) v vp
      exact ⟨q,qv,(read i q).mpr ⟨(both i).mpr (.inl ib),(both q).mpr (.inr qv.1),
        fun k _ ki => hf.2 j k i ji ki ▸ jq⟩⟩
    · exact ⟨v,below_refl_l ord vp.1 vp.2.1,(read i v).mpr
        ⟨(both i).mpr (.inl ib),(both v).mpr (.inr vp.1),fun k _ ki => (h ⟨k,ki⟩).elim⟩⟩
  have hl : ∀ i, M.mem i β → Lower_d M B R z (fun q => Entry_d M i q K) := by
    intro i ib v q vb qv iv
    exact (read i q).mpr ⟨(both i).mpr (.inl ib),(both q).mpr (.inr qv.1),
      fun j ja ji => lower j ja v q vb qv (((read i v).mp iv).2.2 j ja ji)⟩
  obtain ⟨q,qp,all⟩ := dist K hd hl pb pn
  refine ⟨q,qp,fun j ja => ?_⟩
  obtain ⟨i,ib,ji⟩ := hf.1.2.2 j ja
  exact ((read i q).mp (all i ib)).2.2 j ja ji

variable (r : Run M B R z G)

/-- A small subset of a ground set has an old enumeration whenever the
forcing is distributive at its size. The range is an actual ground set. -/
theorem old_subset (dist : Distributive_d (M := M) B R z α)
    {T : r.N.Domain} (sub : r.N.MemberSubset T (r.j X))
    (small : r.N.CardinalLessOrEqual (pairs r.extZ) T (r.j α)) :
    ∃ A, M.MemberSubset A X ∧ M.CardinalLessOrEqual (pairs r.zfc) A α ∧ r.j A = T := by
  have zf := ZFC.models_zf_l r.zfc
  have ze := ZFC.models_zf_l r.extZ
  by_cases h : ∃ t, r.N.mem t T
  · obtain ⟨t,ht⟩ := h
    obtain ⟨f,hf⟩ := small
    obtain ⟨F,hF,back⟩ := ZF.injection_retract_l (pairs r.extZ) ze hf (fun _ => id) ht
    have fx : r.N.IsSetFunctionFromTo (pairs r.extZ) F (r.j α) (r.j X) := by
      refine ⟨hF.1,hF.2.1,fun i hi => ?_⟩
      obtain ⟨x,hx,ix⟩ := hF.2.2 i hi
      exact ⟨x,sub x hx,ix⟩
    obtain ⟨g,hg,eq⟩ := no_new_functions_l r.order zf r.gen dist r.accepted r.j r.checks r.full fx
    subst F
    obtain ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf (pairs r.zfc) hg.1 hg.2.1
    have ga : M.IsSetFunctionFromTo (pairs r.zfc) g α A := by
      refine ⟨hg.1,hg.2.1,fun i hi => ?_⟩
      obtain ⟨x,_,ix⟩ := hg.2.2 i hi
      exact ⟨x,(ran x).mpr ⟨i,ix⟩,ix⟩
    refine ⟨A,?_,ZFC.surjection_bound_l (pairs r.zfc) r.zfc ga ?_,?_⟩
    · intro x hx
      obtain ⟨i,ix⟩ := (ran x).mp hx
      exact hg.output_mem_of_pairMember ix
    · intro x hx
      obtain ⟨i,ix⟩ := (ran x).mp hx
      exact ⟨i,hg.input_mem_of_pairMember ix,ix⟩
    · apply ze.1.eq_of_same_members
      intro y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := (r.full A y).mp hy
        obtain ⟨i,ix⟩ := (ran x).mp hx
        exact hF.output_mem_of_pairMember (r.entry.mp ix)
      · intro hy
        obtain ⟨i,_,yi⟩ := hf.1.2.2 y hy
        obtain ⟨j,x,jx,_,rfl⟩ := r.pull (back y i yi)
        exact r.mem.mpr ((ran x).mpr ⟨j,jx⟩)
  · obtain ⟨A,empty⟩ := KP.exists_empty (ZF.modelsKP zf)
    refine ⟨A,fun x hx => (empty x hx).elim,
      ZF.exists_inclusionInjection zf _ (fun x hx => (empty x hx).elim),?_⟩
    apply ze.1.eq_of_same_members
    intro y
    exact ⟨fun hy => by obtain ⟨x,hx,_⟩ := (r.full A y).mp hy; exact (empty x hx).elim,
      fun hy => (h ⟨y,hy⟩).elim⟩

theorem small_cover (ok : d.Valid r.zfc) (cc : Ccc_d M (pairs r.zfc) d.L B R z)
    (dist : Distributive_d (M := M) B R z d.θ) : Prep.SmallCover r d.ω := by
  intro κ α X T o wk ak sub small
  by_cases al : M.mem α d.L
  · have short := (ok.params.lambda.2 _ (ok.params.lambda.1.mem al)).mp al
    obtain ⟨A,ax,aa,eq⟩ := old_subset r (distributive_of_injection r.order dist short) sub small
    exact ⟨A,α,ax,ak,aa,eq.symm ▸ (show r.N.MemberSubset T T from fun _ => id)⟩
  · exact Prep.cover_large r ok.params.omega ok.params.lambda.1 cc o wk ak al sub small

end Erdos739.Direct
