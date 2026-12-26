module

public import Erdos739.PrepRowDecide
public import Erdos739.PrepAmalgamate

@[expose] public section

/-!
# The thinning problem in Lemma 2(ii)

The input to thinning is an internal relation of indices and tagged
conditions. The tags are one colour and one countable function. There
are no names, generics, or assumptions about decisions in the statement
of the combinatorial problem.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel

/-- For index α record the condition code x, a colour k and the decided
initial segment t. The latter has domain exactly the profile height. -/
def Tagged {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω θ L E S α : M.Domain) (s : State M) (k t : M.Domain) : Prop :=
  s.Valid I ω θ L E ∧ M.mem α s.support ∧ M.mem k θ ∧ M.IsSetFunctionFromTo I t s.height θ ∧
    ∃ x v, s.Code x ∧ Triple v x k t ∧ Entry_d M α v S

/-- The pair version of the CH thinning argument. The common tags and
common distinguished row are required in addition to alignment. -/
def Thinning {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω θ L E : M.Domain) : Prop :=
  ∀ S, (∀ α, M.mem α L → ∃ s k t, Tagged I ω θ L E S α s k t) →
    ∃ α β s u k t, α ≠ β ∧ Tagged I ω θ L E S α s k t ∧ Tagged I ω θ L E S β u k t ∧
      Aligned s u ∧ SameRow s.rows α u.rows β

set_predicate Decisions / decisions_m (B R z b τ σ p α x k t) in M :=
  ⟪Below_d(B,R,z,x,p) ∧ old_value_sat_l(B,R,z,b,τ,x,α,k) ∧
    ∀ j c, entry_sat_l(j,c,t) → RowValue(B,R,z,b,σ,x,α,j,c)⟫

variable {ω θ L E B R z b a τ σ p q W α : M.Domain}
  {Z : M.Models ZFC} (O : ProductOrder (pairs Z) ω θ L E B R z)
  (params : Parameters (pairs Z) ω θ L E)
  (prod : M.IsCartesianProduct (pairs Z) W L θ)
  (colour : Certified M B R z b a τ L θ) (answers : Certified M B R z b a σ W θ)

/-- The relation is a set in the ground model. All decided restrictions
belong to the power set of θ × θ. -/
theorem decision_set (zf : M.Models ZF)
    (B R z b τ σ p θ L : M.Domain) :
    ∃ S, ∀ α v x k t, Triple v x k t →
      (Entry_d M α v S ↔ M.mem α L ∧ M.mem x B ∧ M.mem k θ ∧
        (∀ u, M.mem u t → ∃ i, M.mem i θ ∧ ∃ c, M.mem c θ ∧ KPair_d M u i c) ∧
        Decisions B R z b τ σ p α x k t) := by
  let J := kp_pair_l (ZF.modelsKP zf)
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct zf J θ θ
  obtain ⟨A,hA⟩ := ZF.exists_powerSet zf P
  obtain ⟨V,hV⟩ := triple_space zf B θ A
  obtainₛ U, both := ⟪L ∪ V⟫
  obtainₛ S, rel, spec := ⟪α, v ∈ U | α ∈ L ∧ v ∈ V ∧
    ∃ x k t, Triple(v,x,k,t) ∧ Decisions(B,R,z,b,τ,σ,p,α,x,k,t)⟫ using J
  refine ⟨S,fun α v x k t code => ?_⟩
  constructor
  · intro edge
    obtain ⟨_,_,ha,hv,_,_,_,r,dec⟩ := (spec α v).mp edge
    obtain ⟨rfl,rfl,rfl⟩ := Triple.unique code r
    obtain ⟨_,hx,_,hk,_,ht,r'⟩ := (hV v).mp hv
    obtain ⟨rfl,rfl,rfl⟩ := Triple.unique code r'
    exact ⟨ha,hx,hk,fun u hu => (hP u).mp ((hA t).mp ht u hu),dec⟩
  · rintro ⟨ha,hx,hk,ht,dec⟩
    have ta := (hA t).mpr (fun u hu => (hP u).mpr (ht u hu))
    have hv := (hV v).mpr ⟨x,hx,k,hk,t,ta,code⟩
    exact (spec α v).mpr ⟨(both α).mpr (.inl ha),(both v).mpr (.inr hv),ha,hv,x,k,t,code,dec⟩

include O params prod colour answers

theorem one_index (pa : Below_d M B R z p a) (ha : M.mem α L) :
    ∃ s : State M, ∃ x k t, s.Code x ∧ s.Valid (pairs Z) ω θ L E ∧ M.mem α s.support ∧
      M.mem k θ ∧ M.IsSetFunctionFromTo (pairs Z) t s.height θ ∧
      Decisions B R z b τ σ p α x k t := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨s,sp,hs⟩ := O.unpack pa.1 pa.2.1
  obtain ⟨r,hr,rs,ar,_⟩ := State.add_index zf params hs ha
  obtain ⟨w,rw⟩ := r.code_exists zf
  have wp := O.below rw hr sp hs rs
  have wa := below_trans_l O.order colour.below.1 wp pa
  obtain ⟨m,n,cm,cn,fn⟩ := colour.typed
  obtain ⟨y,yw,k,hk,ak⟩ := old_value_dense_l O.order zf fn colour.base colour.below cm cn ha w wa
  have ya := below_trans_l O.order colour.below.1 yw wa
  obtain ⟨u,x,ux,hu,xy,dec⟩ := decide_height O params prod answers ha ya
  have xw := below_trans_l O.order wp.1 xy yw
  have xa := below_trans_l O.order colour.below.1 xy ya
  let d := u.height
  let I := pairs Z
  obtainₛ t, typed, read := ⟪j ∈ d ↦ c ∈ θ | c ∈ θ ∧ RowValue(B,R,z,b,σ,x,α,j,c)⟫ using I
  case total => exact dec
  case unique => exact fun _ _ _ _ h l => row_unique O answers xa h.2 l.2
  exact ⟨u,x,k,t,ux,hu,(O.le ux rw xw.2.2).2.1 α ar,hk,typed,
    below_trans_l O.order pa.1 xw wp,colour.lower O.order zf yw.1 xy ak,
    fun j c jc => ((read j c).mp jc).2.2⟩

/-- The input to thinning exists even when all assignments depend on
both factors of the product. -/
theorem two_indices (thin : Thinning (pairs Z) ω θ L E) (pa : Below_d M B R z p a) :
    ∃ α β s u k t x y, α ≠ β ∧ State.Valid (pairs Z) ω θ L E s ∧
      State.Valid (pairs Z) ω θ L E u ∧ M.mem α s.support ∧ M.mem β u.support ∧
      Aligned s u ∧ SameRow s.rows α u.rows β ∧ s.Code x ∧ u.Code y ∧
      M.IsSetFunctionFromTo (pairs Z) t s.height θ ∧
      Decisions B R z b τ σ p α x k t ∧ Decisions B R z b τ σ p β y k t := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨S,spec⟩ := decision_set zf B R z b τ σ p θ L
  have total : ∀ α, M.mem α L → ∃ s k t, Tagged (pairs Z) ω θ L E S α s k t := by
    intro i hi
    obtain ⟨s,x,k,t,sx,hs,isup,hk,fn,dec⟩ := one_index O params prod colour answers pa hi
    obtain ⟨v,hv⟩ := Triple.exists zf x k t
    refine ⟨s,k,t,hs,isup,hk,fn,x,v,sx,hv,
      (spec _ _ _ _ _ hv).mpr ⟨hi,dec.1.1,hk,?_,dec⟩⟩
    intro u hu
    obtain ⟨j,c,code⟩ := fn.1.1 u hu
    have jc : M.PairMember (pairs Z) j c t := ⟨u,code,hu⟩
    exact ⟨j,params.theta.1.transitive _ hs.1 j (fn.input_mem_of_pairMember jc),
      c,fn.output_mem_of_pairMember jc,code⟩
  obtain ⟨i,j,s,u,k,t,ne,⟨hs,hi,_,fn,x,v,sx,hv,iv⟩,⟨hu,hj,_,_,y,w,uy,hw,jw⟩,
    align,eq⟩ := thin S total
  exact ⟨i,j,s,u,k,t,x,y,ne,hs,hu,hi,hj,align,eq,sx,uy,fn,
    ((spec _ _ _ _ _ hv).mp iv).2.2.2.2, ((spec _ _ _ _ _ hw).mp jw).2.2.2.2⟩

end Erdos739.Prep
