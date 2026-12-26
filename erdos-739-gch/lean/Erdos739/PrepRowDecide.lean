module

public import Erdos739.PrepRounds

@[expose] public section

/-!
# Deciding the answers at a distinguished index

An assignment of functions is read as a single map on λ × θ. One step
decides the slice {α} × δ at the current profile height δ.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel

set_predicate RowValue / rowValue_m (B R z b σ x α j c) in M :=
  ⟪∃ t, kpair0_sat_l(t,α,j) ∧ old_value_sat_l(B,R,z,b,σ,x,t,c)⟫

set_predicate DecidesRow / decidesRow_m (B R z b σ x α d θ) in M :=
  ⟪∀ j ∈ d, ∃ c ∈ θ, RowValue(B,R,z,b,σ,x,α,j,c)⟫

set_predicate RowRound / rowRound_m (B R z b σ α θ x y) in M :=
  ⟪Below_d(B,R,z,y,x) ∧ ∃ d A F l D, Pack(x,d,A,F,l,D) ∧
    (∃ h X P n Q, Pack(y,h,X,P,n,Q) ∧ d ∈ h) ∧ DecidesRow(B,R,z,b,σ,y,α,d,θ)⟫

variable {ω θ L E B R z b a τ σ p q W α : M.Domain}
  {Z : M.Models ZFC} (O : ProductOrder (pairs Z) ω θ L E B R z)
  (params : Parameters (pairs Z) ω θ L E)
  (prod : M.IsCartesianProduct (pairs Z) W L θ)
  (colour : Certified M B R z b a τ L θ) (answers : Certified M B R z b a σ W θ)

theorem RowValue.lower {j c} (h : RowValue B R z b σ p α j c)
    (ord : Cond_order_d M B R z) (zf : M.Models ZF) (bb : M.mem b B)
    (name : Name_d M B σ) (pb : M.mem p B) (qp : Below_d M B R z q p) :
    RowValue B R z b σ q α j c := by
  obtain ⟨t,ct,old⟩ := h
  exact ⟨t,ct,old_value_lower_l ord zf bb name p q pb qp old⟩

include O answers in
theorem row_unique {j c v} (pa : Below_d M B R z p a)
    (hc : RowValue B R z b σ p α j c) (hv : RowValue B R z b σ p α j v) : c = v := by
  obtain ⟨t,ct,tc⟩ := hc
  obtain ⟨u,cu,uv⟩ := hv
  have eq := kpair_unique_l M Z.1 ct cu
  subst u
  exact answers.unique O.order (ZFC.models_zf_l Z) pa tc uv

include O params prod answers

theorem decide_slice (ha : M.mem α L) {d} (hd : M.mem d θ) (pa : Below_d M B R z p a) :
    ∃ q, Below_d M B R z q p ∧ DecidesRow B R z b σ q α d θ := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ Y, im, f, fn, graph := ⟪j ∈ d ↦ t | kpair0_sat_l(t,α,j)⟫ using I
  case total => exact fun j _ => I.total α j
  case unique => exact fun _ _ _ _ => kpair_unique_l M Z.1
  have sub : M.MemberSubset Y W := by
    intro t ht
    obtain ⟨j,hj,ct⟩ := (im t).mp ht
    exact (prod t).mpr ⟨α,ha,j,params.theta.1.transitive d hd j hj,ct⟩
  obtain ⟨g,hg⟩ := ZFC.surjection_bound_l I Z fn (by
    intro t ht
    obtain ⟨j,hj,ct⟩ := (im t).mp ht
    exact ⟨j,hj,(graph j t).mpr ⟨hj,ct⟩⟩)
  obtain ⟨k,hk⟩ := (params.theta.2 _ (params.theta.1.mem hd)).mp hd
  have small := ZF.exists_compositionInjection zf I hg hk
  obtain ⟨x,xp,dec⟩ := answers.decide O.order zf (O.distributive params) sub small p pa
  refine ⟨x,xp,fun j hj => ?_⟩
  obtain ⟨t,ty,jt⟩ := fn.2.2 j hj
  obtain ⟨c,hc,old⟩ := dec t ty
  exact ⟨c,hc,t,((graph j t).mp jt).2,old⟩

theorem row_round (ha : M.mem α L) (pa : Below_d M B R z p a) :
    ∃ q, RowRound B R z b σ α θ p q := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨s,sp,hs⟩ := O.unpack pa.1 pa.2.1
  obtain ⟨x,xp,dec⟩ := decide_slice O params prod answers ha hs.1 pa
  obtain ⟨t,tx,ht⟩ := O.unpack xp.1 xp.2.1
  obtain ⟨u,hu,ut,du,_⟩ := State.advance zf params ht hs.1
  obtain ⟨y,uy⟩ := u.code_exists zf
  have yx := O.below uy hu tx ht ut
  refine ⟨y,below_trans_l O.order pa.1 yx xp,_,_,_,_,_,sp,⟨_,_,_,_,_,uy,du⟩,fun j hj => ?_⟩
  obtain ⟨c,hc,val⟩ := dec j hj
  exact ⟨c,hc,val.lower O.order zf answers.base answers.name xp.1 yx⟩

theorem decide_height (ha : M.mem α L) (pa : Below_d M B R z p a) :
    ∃ u : State M, ∃ x, u.Code x ∧ u.Valid (pairs Z) ω θ L E ∧ Below_d M B R z x p ∧
      DecidesRow B R z b σ x α u.height θ := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ T, rel, graph := ⟪x, y ∈ B | RowRound(B,R,z,b,σ,α,θ,x,y)⟫ using I
  obtain ⟨f,hf,⟨e,ep⟩,next⟩ := iterate_below O params (P := RowRound B R z b σ α θ)
    pa graph (fun _ _ h => h.1)
    (fun _ xp => row_round O params prod answers ha (below_trans_l O.order answers.below.1 xp pa))
  obtain ⟨u,un,hu,lower⟩ := chain_union O hf params
  obtain ⟨x,ux⟩ := u.code_exists zf
  have below {i y} (iy : Entry_d M i y f) : Below_d M B R z x y := by
    obtain ⟨s,sy,hs⟩ := O.unpack (hf.1.output_mem_of_pairMember iy) (hf.2.1 i y iy)
    exact O.below ux hu sy hs (lower s ⟨i,y,iy,sy⟩)
  refine ⟨u,x,ux,hu,below ep,fun j hj => ?_⟩
  obtain ⟨s,⟨i,y,iy,sy⟩,js⟩ := (un.heights j).mp hj
  obtain ⟨k,t,kt,ty,d,A,F,l,D,code,_,dec⟩ := next i y iy
  have eq := State.Code.unique (p := s) (q := ⟨d,A,F,l,D⟩) sy code
  subst s
  obtain ⟨c,hc,val⟩ := dec j js
  exact ⟨c,hc,val.lower O.order zf answers.base answers.name ty.1 (below kt)⟩

end Erdos739.Prep
