module

public import Erdos739.PrepBound

@[expose] public section

/-!
# The ω rounds of the diamond construction

The second name selects, for each input, a strictly larger member of
the club. Closing the limit length under this name will put it in the club.
Both names may use the entire product.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.InnerModel

set_predicate LengthOf / lengthOf_m (x l) in M :=
  ⟪∃ d A F D, Pack(x,d,A,F,l,D)⟫

set_predicate Round / round_m (B R z b τ σ x y) in M :=
  ⟪Below_d(B,R,z,y,x) ∧ ∃ i j, LengthOf(x,i) ∧ LengthOf(y,j) ∧ i ∈ j ∧
    Decides(B,R,z,b,τ,y,i,j) ∧ Decides(B,R,z,b,σ,y,i,j)⟫

variable {ω θ L E B R z b a τ σ p : M.Domain}
  {Z : M.Models ZFC} (O : ProductOrder (pairs Z) ω θ L E B R z)
  (params : Parameters (pairs Z) ω θ L E)
  (first : Certified M B R z b a τ θ θ) (second : Certified M B R z b a σ θ θ)

theorem State.Code.length_eq {s : State M} {x i} (h : s.Code x) (l : LengthOf x i) :
    s.length = i := by
  obtain ⟨d,A,F,D,k⟩ := l
  exact congrArg State.length (h.unique (q := ⟨d,A,F,i,D⟩) k)

include O params first second

theorem round_exists (pa : Below_d M B R z p a) :
    ∃ q, Round B R z b τ σ p q := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨s,sp,hs⟩ := O.unpack pa.1 pa.2.1
  obtain ⟨x,xp,v,vt,dec⟩ := decide_bounded O params first hs.len pa
  obtain ⟨y,yx,w,wt,dec'⟩ := decide_bounded O params second hs.len
    (below_trans_l O.order first.below.1 xp pa)
  obtain ⟨t,ty,ht⟩ := O.unpack yx.1 yx.2.1
  obtain ⟨k,kt,vk,wk⟩ := higher zf (params.limit zf) vt wt
  obtain ⟨l,lt,kl,sl⟩ := higher zf (params.limit zf) kt hs.len
  obtain ⟨u,hu,ut,_,lu,_⟩ := State.advance zf params ht lt
  obtain ⟨q,uq⟩ := u.code_exists zf
  have qy := O.below uq hu ty ht ut
  have qx := below_trans_l O.order xp.1 qy yx
  have ol := (params.theta.1.mem hu.len).transitive l lu
  have ok := (params.theta.1.mem kt).transitive
  have sub := fun m hm => (params.theta.1.mem lt).transitive k kl m hm
  have vu : M.MemberSubset v u.length := fun m hm => ol m (sub m (ok v vk m hm))
  have wu : M.MemberSubset w u.length := fun m hm => ol m (sub m (ok w wk m hm))
  exact ⟨q, below_trans_l O.order pa.1 qx xp, s.length, u.length,
    ⟨_,_,_,_,sp⟩, ⟨_,_,_,_,uq⟩, ol _ sl,
    (dec.lower O.order zf first.base first.name xp.1 qx).enlarge vu,
    (dec'.lower O.order zf second.base second.name yx.1 qy).enlarge wu⟩

omit first second in
/-- DC is applied to the internal cone and a set of pairs obtained by
Separation. This gives an internal chain even when ω is nonstandard. -/
theorem iterate_below {P : M.Domain → M.Domain → Prop} {T}
    (pa : Below_d M B R z p a)
    (graph : ∀ x y, Entry_d M x y T ↔ M.mem x B ∧ M.mem y B ∧ P x y)
    (lower : ∀ x y, P x y → Below_d M B R z y x)
    (stepBelow : ∀ x, Below_d M B R z x p → ∃ y, P x y) :
    ∃ f, Chain_d (pairs Z) B R z ω f ∧
      (∃ e, Entry_d M e p f) ∧
      ∀ i x, Entry_d M i x f → ∃ j y, Entry_d M j y f ∧ P x y := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ X, cone := ⟪x ∈ B | Below_d(B,R,z,x,p)⟫
  have step : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.PairMember I x y T := by
    intro x hx
    have xp := ((cone x).mp hx).2
    obtain ⟨y,hy⟩ := stepBelow x xp
    have yx := lower x y hy
    have yX := (cone y).mpr ⟨yx.1, below_trans_l O.order pa.1 yx xp⟩
    exact ⟨y,yX,(graph x y).mpr ⟨xp.1,yx.1,hy⟩⟩
  have px := (cone p).mpr ⟨pa.1,below_refl_l O.order pa.1 pa.2.1⟩
  obtain ⟨f,fn,start,next⟩ := ZFC.dc_l I Z params.omega X T p px step
  have read i j x y (ji : M.SuccessorOf j i) (ix : Entry_d M i x f) (jy : Entry_d M j y f) :=
    ((graph x y).mp (next i j x y ji ix jy)).2.2
  obtain ⟨e,empty,_⟩ := params.omega.1.1
  refine ⟨f, ⟨⟨fn.1,fn.2.1,?_⟩, ?_, ?_⟩, ⟨e,start e empty⟩, ?_⟩
  · intro i hi
    obtain ⟨x,hx,ix⟩ := fn.2.2 i hi
    exact ⟨x,((cone x).mp hx).1,ix⟩
  · exact fun _ x ix => ((cone x).mp (fn.output_mem_of_pairMember ix)).2.2.1
  · exact fun i j x y ji ix jy => (lower x y (read i j x y ji ix jy)).2.2
  · intro i x ix
    obtain ⟨j,ji,jw⟩ := params.omega.1.2 i (fn.input_mem_of_pairMember ix)
    obtain ⟨y,_,jy⟩ := fn.2.2 j jw
    exact ⟨j,y,jy,read i j x y ji ix jy⟩

theorem rounds (pa : Below_d M B R z p a) :
    ∃ f, Chain_d (pairs Z) B R z ω f ∧
      (∃ e, Entry_d M e p f) ∧
      ∀ i x, Entry_d M i x f → ∃ j y, Entry_d M j y f ∧ Round B R z b τ σ x y := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtainₛ T, rel, graph := ⟪x, y ∈ B | Round(B,R,z,b,τ,σ,x,y)⟫ using I
  exact iterate_below O params (P := Round B R z b τ σ) pa graph (fun _ _ h => h.1)
    (fun _ xp => round_exists O params first second (below_trans_l O.order first.below.1 xp pa))

end Erdos739.Prep
