module

public import Erdos739.PrepTags
public import Erdos739.PrepDiamond

@[expose] public section

/-!
# Lemma 2(ii) from the thinning argument

The dense set records the two indices and their common decisions.
The first split is forced by the condition's height and support alone.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing YesMetaZFC.SetTheory.InnerModel

set_predicate MatchHit / matchHit_m (B R z b τ σ x) in M :=
  ⟪∃ d A F l D, Pack(x,d,A,F,l,D) ∧ ∃ α ∈ A, ∃ β ∈ A,
    ¬ Formula.satisfies_extensionalEq_iff_eq(α,β) ∧
    (∀ j c, Cell(F,α,j,c) → Cell(F,β,j,c)) ∧
    (∃ k, old_value_sat_l(B,R,z,b,τ,x,α,k) ∧ old_value_sat_l(B,R,z,b,τ,x,β,k)) ∧
    ∀ j ∈ d, ∃ c, RowValue(B,R,z,b,σ,x,α,j,c) ∧ RowValue(B,R,z,b,σ,x,β,j,c)⟫

section
variable {ω θ L E B R z b a τ σ p q W α : M.Domain}
  {Z : M.Models ZFC} (O : ProductOrder (pairs Z) ω θ L E B R z)
  (params : Parameters (pairs Z) ω θ L E)
  (prod : M.IsCartesianProduct (pairs Z) W L θ)
  (colour : Certified M B R z b a τ L θ) (answers : Certified M B R z b a σ W θ)
include O params prod colour answers

theorem match_dense (thin : Thinning (pairs Z) ω θ L E) :
    Dense_d M B R z (MatchHit B R z b τ σ) a := by
  intro p pa
  obtain ⟨i,j,s,u,k,t,x,y,ne,hs,hu,hi,hj,align,eq,sx,uy,fn,dx,dy⟩ :=
    two_indices O params prod colour answers thin pa
  have zf := ZFC.models_zf_l Z
  obtain ⟨v,hv,vs,vu,ht,iv,jv,same⟩ := align.merge_rows zf params hs hu hi hj eq
  obtain ⟨q,vq⟩ := v.code_exists zf
  have qx := O.below vq hv sx hs vs
  have qy := O.below vq hv uy hu vu
  refine ⟨q,below_trans_l O.order pa.1 qx dx.1,_,_,_,_,_,vq,i,iv,j,jv,ne,
    fun m c => (same m c).mp, ⟨k,colour.lower O.order zf dx.1.1 qx dx.2.1,
      colour.lower O.order zf dy.1.1 qy dy.2.1⟩,?_⟩
  intro m hm
  obtain ⟨c,_,mc⟩ := fn.2.2 m (ht ▸ hm)
  exact ⟨c, (dx.2.2 m c mc).lower O.order zf answers.base answers.name dx.1.1 qx,
    (dy.2.2 m c mc).lower O.order zf answers.base answers.name dy.1.1 qy⟩

end

/-- Reindex the internal family by ordered pairs to obtain a single
function name on the old product λ × θ. -/
theorem flatten (zf : M.Models ZF) {W L θ U}
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP zf)) W L θ)
    (rows : Rows (kp_pair_l (ZF.modelsKP zf)) U L θ θ) :
    ∃ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zf)) f W θ ∧
      ∀ t α j c u, KPair_d M t α j → Entry_d M α u U → Entry_d M t c f → Entry_d M j c u := by
  let I := kp_pair_l (ZF.modelsKP zf)
  obtainₛ f, fn, read := ⟪t ∈ W ↦ c ∈ θ | ∃ α j u,
    kpair0_sat_l(t,α,j) ∧ entry_sat_l(α,u,U) ∧ entry_sat_l(j,c,u)⟫ using I
  case total =>
    intro t ht
    obtain ⟨α,ha,j,hj,code⟩ := (prod t).mp ht
    obtain ⟨u,au⟩ := (rows.2.1 α).mp ha
    obtain ⟨c,_,jc⟩ := (rows.row au).2.2 j hj
    exact ⟨c,α,j,u,code,au,jc⟩
  case unique =>
    rintro t _ c k ⟨α,j,u,h,au,jc⟩ ⟨β,i,v,l,bv,ik⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h l
    have eq := rows.1.2 _ _ _ au bv
    subst v
    exact (rows.row au).1.2 _ _ _ jc ik
  case bound =>
    rintro t c _ ⟨_,_,_,_,au,jc⟩
    exact (rows.row au).output_mem_of_pairMember jc
  refine ⟨f,fn,fun t α j c u code au tc => ?_⟩
  obtain ⟨_,β,i,v,h,bv,ic⟩ := (read t c).mp tc
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code h
  exact (rows.1.2 _ _ _ bv au) ▸ ic

variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop} {r : Run M B R z G}
  {T H : r.N.Domain} (tables : Tables r θ L E T H)
  (O : ProductOrder (pairs r.zfc) ω θ L E B R z) (params : Parameters (pairs r.zfc) ω θ L E)

include tables O params

theorem Tables.matching (thin : Thinning (pairs r.zfc) ω θ L E) :
    Matching (pairs r.extZ) T (r.j L) (r.j θ) := by
  intro K U kfn rows
  have zf := ZFC.models_zf_l r.zfc
  obtain ⟨W,prod⟩ := ZF.exists_cartesianProduct zf (pairs r.zfc) L θ
  obtain ⟨F,fn,read⟩ := flatten (ZFC.models_zf_l r.extZ)
    (image_product_l (N := r.N) r.j r.inj r.full prod) rows
  obtain ⟨τ,p,x,vk,gp,hτ,gx,xb,xp⟩ := r.name_for_map kfn
  obtain ⟨σ,q,y,vf,gq,hσ,gy,_,yq⟩ := r.name_for_map fn
  obtain ⟨a,ga,ax,ay⟩ := r.common gx gy
  have bb := (r.gen.proper _ r.accepted).1
  have pb := (r.gen.proper _ gp).1
  have qb := (r.gen.proper _ gq).1
  have ab := below_trans_l r.order bb ax xb
  have col := Certified.restrict r.order zf hτ bb pb ab (below_trans_l r.order pb ax xp)
  have ans := Certified.restrict r.order zf hσ bb qb ab (below_trans_l r.order qb ay yq)
  let b := r.b
  obtainₛ S, spec := ⟪t ∈ B | MatchHit(B,R,z,b,τ,σ,t)⟫
  have dense : Dense_d M B R z (fun t => M.mem t S) a := by
    intro t ta
    obtain ⟨u,ut,hit⟩ := match_dense O params prod col ans thin t ta
    exact ⟨u,ut,(spec u).mpr ⟨ut.1,hit⟩⟩
  obtain ⟨t,gt,ts⟩ := r.gen.meets a ga S dense
  obtain ⟨_,d,A,P,l,D,code,i,hi,j,hj,ne,same,⟨k,ik,jk⟩,dec⟩ := (spec t).mp ts
  let s : State M := ⟨d,A,P,l,D⟩
  have cs : Chosen G s := ⟨t,gt,code⟩
  have hs := chosen_valid r O s cs
  have il := r.mem.mpr (hs.2.1 i hi)
  have jl := r.mem.mpr (hs.2.1 j hj)
  obtain ⟨f,hf⟩ := (tables.rows.2.1 _).mp il
  obtain ⟨g,hg⟩ := (tables.rows.2.1 _).mp jl
  obtain ⟨u,hu⟩ := (rows.2.1 _).mp il
  obtain ⟨v,hv⟩ := (rows.2.1 _).mp jl
  have split := tables.split_at_height O cs hi hj ne same hf hg
  refine ⟨_,il,_,jl,fun eq => ne (r.inj eq),f,g,u,v,r.j k,hf,hg,hu,hv,
    old_entry (r := r) vk gt ik,old_entry (r := r) vk gt jk,r.j d,r.mem.mpr hs.1,split,?_⟩
  intro m hm
  obtain ⟨n,nd,rfl⟩ := (r.full d m).mp hm
  obtain ⟨c,⟨s₁,h₁,e₁⟩,s₂,h₂,e₂⟩ := dec n nd
  have uc := read _ _ _ _ _ (image_kpair_l (N := r.N) r.j r.full h₁) hu (old_entry (r := r) vf gt e₁)
  have vc := read _ _ _ _ _ (image_kpair_l (N := r.N) r.j r.full h₂) hv (old_entry (r := r) vf gt e₂)
  exact AgreeAt.of_common (rows.row hu) (rows.row hv) uc vc

end Erdos739.Prep
