module

public import Erdos739.PrepSizes

@[expose] public section

/-! # Counting the preparation conditions and small families of conditions -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing YesMetaZFC.SetTheory.InnerModel
variable {ω θ L E B R z : M.Domain} {Z : M.Models ZFC}
  (params : Parameters (pairs Z) ω θ L E)
  (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))

include params

theorem Parameters.second_infinite : M.IsInfiniteCardinal (pairs Z) ω L := by
  have zf := ZFC.models_zf_l Z
  have wl := params.lambda.1.transitive θ (mem_hartogs zf params.theta.1 params.lambda)
    ω (params.omega_lt zf)
  exact ⟨params.lambda.isCardinal zf _, ZF.exists_inclusionInjection zf _
    (params.lambda.1.transitive _ wl)⟩

include gch

/-- In particular, there are at most λ possible antichains of a poset
of size at most λ with the λ-chain condition. -/
theorem families {X} (hx : M.CardinalLessOrEqual (pairs Z) X L) :
    ∃ U, M.CardinalLessOrEqual (pairs Z) U L ∧
      ∀ s, M.MemberSubset s X → M.CardinalLessOrEqual (pairs Z) s θ → M.mem s U := by
  have zf := ZFC.models_zf_l Z
  apply small_subsets params.omega params.second_infinite params.lambda params.regular.2
    (mem_hartogs zf params.theta.1 params.lambda) _ hx
  intro P pow
  obtain ⟨f,hf⟩ := ground_gch Z gch ω θ P L params.omega params.infinite pow params.lambda
  exact ⟨f,hf.1⟩

/-- The upper bound on size counts the two tables themselves. Each
contains only countably many triples, even though there are λ possible
indices in the first table. -/
theorem order_size (O : ProductOrder (pairs Z) ω θ L E B R z) :
    M.CardinalLessOrEqual (pairs Z) B L := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have inf := params.second_infinite
  have self : M.CardinalLessOrEqual I L L := ZF.exists_inclusionInjection zf I (fun _ => id)
  have tl : M.CardinalLessOrEqual I θ L := ZF.exists_inclusionInjection zf I
    (params.lambda.1.transitive _ (mem_hartogs zf params.theta.1 params.lambda))
  have small {Y} (yc : M.CardinalLessOrEqual I Y ω) := compose_bound zf yc params.infinite.2
  obtain ⟨X,xs,hx⟩ := bounded_triples params.omega inf self tl tl
  obtain ⟨Y,ys,hy⟩ := bounded_triples params.omega inf tl tl tl
  obtain ⟨A,asize,ha⟩ := families params gch self
  obtain ⟨F,fs,hf⟩ := families params gch xs
  obtain ⟨D,ds,hd⟩ := families params gch ys
  obtain ⟨U,us,hu⟩ := bounded_triples params.omega inf tl asize fs
  obtain ⟨V,hv⟩ := ZF.exists_cartesianProduct zf I θ D
  obtain ⟨W,hw⟩ := ZF.exists_cartesianProduct zf I U V
  have vs := ZF.infinite_product_l I zf params.omega inf tl ds hv
  have ws := ZF.infinite_product_l I zf params.omega inf us vs hw
  obtainₛ S, ins := ⟪W ∪ {z}⟫
  apply restrict_bound zf _ (ZF.infinite_insert_l I zf params.omega inf ws ins)
  intro x xb
  apply (ins x).mpr
  by_cases xz : x = z
  · exact .inr xz
  obtain ⟨s,⟨u,v,code,h₁,h₂⟩,hs⟩ := O.unpack xb xz
  have af := ha s.support hs.2.1 (small hs.2.2.1)
  have ff : M.mem s.rows F := by
    apply hf s.rows _ (small (params.rectangle_small hs.1 hs.2.2.1 hs.rect))
    intro t ht
    obtain ⟨a,h,j,k,c,hc,tr⟩ := hs.rect.1 t ht
    exact (hx t).mpr ⟨a,hs.2.1 a h,j,params.theta.1.transitive _ hs.1 j k,c,
      params.even_sub c hc,tr⟩
  have dd : M.mem s.guesses D := by
    apply hd s.guesses _ (small (params.guesses_small hs.len hs.tri))
    intro t ht
    obtain ⟨i,hi,j,hj,c,hc,tr⟩ := hs.tri.1 t ht
    have it := params.theta.1.transitive _ hs.len i hi
    have sub := params.theta.1.transitive i it
    exact (hy t).mpr ⟨i,it,j,sub j hj,c,sub c hc,tr⟩
  exact .inl ((hw x).mpr ⟨u,(hu u).mpr ⟨_,hs.1,_,af,_,ff,h₁⟩,
    v,(hv v).mpr ⟨_,hs.len,_,dd,h₂⟩,code⟩)

section
omit gch

set_predicate SingletonCondition / singletonCondition_m (e i x) in M :=
  ⟪∃ A, Pack(x,e,A,e,e,e) ∧ i ∈ A ∧ ∀ a ∈ A, Formula.satisfies_extensionalEq_iff_eq(a,i)⟫

/-- The height-zero singleton supports give an internal injection of λ. -/
theorem order_lower (O : ProductOrder (pairs Z) ω θ L E B R z) :
    M.CardinalLessOrEqual (pairs Z) L B := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨e,empty,ew⟩ := params.omega.1.1
  have et := params.theta.1.transitive ω (params.omega_lt zf) e ew
  have es : M.CardinalLessOrEqual I e ω :=
    ZF.exists_inclusionInjection zf I (fun x hx => (empty x hx).elim)
  have sing : Single e := fun _ _ _ _ ⟨x,hx,_⟩ => (empty x hx).elim
  have tri : Guesses e e := ⟨fun x hx => (empty x hx).elim,fun x hx => (empty x hx).elim,sing⟩
  let ρ : Env M 1 := ⟨fun _ => e,fun _ => e⟩
  let φ : BinarySchema 1 := {code := closedₛ (singletonCondition_m (.bound 2) (.bound 1) .newest)}
  have read i x : φ.denote ρ i x ↔ SingletonCondition e i x :=
    readₛ singletonCondition_sat_l Z.1 ..
  obtain ⟨f,fn,ok⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := L) (Y := B) (by
    intro i hi
    obtainₛ A, ins := ⟪e ∪ {i}⟫
    have one a (ha : M.mem a A) := ((ins a).mp ha).resolve_left (empty a)
    let s : State M := ⟨e,A,e,e,e⟩
    have rect : Rectangle e A e E :=
      ⟨fun x hx => (empty x hx).elim,fun _ _ x hx => (empty x hx).elim,sing,
       fun _ _ _ _ ⟨x,hx,_⟩ => (empty x hx).elim⟩
    have hs : s.Valid I ω θ L E := ⟨et,fun a ha => (one a ha).symm ▸ hi,
      ZF.countable_insert_l I zf params.omega es ins,rect,et,tri⟩
    obtain ⟨x,sx⟩ := s.code_exists zf
    exact ⟨x,(O.pack sx hs).1,(read i x).mpr ⟨A,sx,(ins i).mpr (.inr rfl),one⟩⟩)
  refine ⟨f,fn,fun i j x ix jx => ?_⟩
  obtain ⟨A,px,hi,_⟩ := (read _ _).mp (ok _ _ ix)
  obtain ⟨C,qx,_,one⟩ := (read _ _).mp (ok _ _ jx)
  have eq := State.Code.unique (p := ⟨e,A,e,e,e⟩) (q := ⟨e,C,e,e,e⟩) px qx
  have same : A = C := congrArg State.support eq
  exact one i (same ▸ hi)

end

end Erdos739.Prep
