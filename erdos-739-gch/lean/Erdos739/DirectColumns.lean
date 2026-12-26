module

public import Erdos739.LemmaThree

@[expose] public section

/-!
# Section 4. Simultaneous extension of the supported columns

A column family is one internal function on the support, with each
value an internal colouring. Here we keep the table requirements
separate from the earlier-stage forcing decisions in (4).
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
open Erdos739.Q

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Family / family_m[𝒞] (ω E α D K T) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(T) ∧ Formula.satisfies_isDomain_iff(K,T) ∧
    ∀ ξ f, pairIn(ξ,f,T) → functionFromTo(f,α,ω) ∧ OmitsRecords(ω,E,f,α,D)⟫

set_predicate Preserves / preserves_m[𝒞] (α T W) in M using I :=
  ⟪∀ ξ f, pairIn(ξ,f,T) → ∃ g, pairIn(ξ,g,W) ∧ Formula.satisfies_isRestriction_iff(f,g,α)⟫

/-- Every monochromatic edge in W was already monochromatic in T. -/
set_predicate Inherited / inherited_m[𝒞] (A T W) in M using I :=
  ⟪∀ ξ g, pairIn(ξ,g,W) → ∀ x y, pairIn(x,y,A) → SameValue(g,x,y) →
    ∃ f, pairIn(ξ,f,T) ∧ SameValue(f,x,y)⟫

set_predicate Choose / choose_m[𝒞] (ω E α β A D T ξ g) in M using I :=
  ⟪functionFromTo(g,β,ω) ∧ OmitsRecords(ω,E,g,β,D) ∧
    ((∃ f, pairIn(ξ,f,T) ∧ Formula.satisfies_isRestriction_iff(f,g,α) ∧ ProperNew(A,α,g)) ∨
      ((¬ ∃ f, pairIn(ξ,f,T)) ∧ Proper(A,g)))⟫

end

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E α β γ K J T W A D f g x y ξ : M.Domain} {p q : Q.State M}

theorem Preserves.sub (old : Family I ω E α D K T) {D'}
    (new : Family I ω E β D' J W) (le : Preserves I α T W) : M.MemberSubset K J := by
  intro i hi
  obtain ⟨f,hf⟩ := (old.2.1 i).mp hi
  obtain ⟨g,hg,_⟩ := le i f hf
  exact (new.2.1 i).mpr ⟨g,hg⟩

theorem Preserves.trans {X} (ab : M.MemberSubset α β)
    (left : Preserves I α T W) (right : Preserves I β W X) : Preserves I α T X := by
  intro i f hf
  obtain ⟨g,ig,fg⟩ := left i f hf
  obtain ⟨v,iv,gv⟩ := right i g ig
  refine ⟨v,iv,fg.1,fun x c => ?_⟩
  constructor
  · intro xc
    obtain ⟨xa,xg⟩ := (fg.2 x c).mp xc
    exact ⟨xa,((gv.2 x c).mp xg).2⟩
  · rintro ⟨xa,xv⟩
    exact (fg.2 x c).mpr ⟨xa,(gv.2 x c).mpr ⟨ab x xa,xv⟩⟩

/-- Pull the edge as well as its two equal values back to the old graph. -/
theorem Inherited.edge (le : q.Extends I p) (fam : Family I ω E p.length p.records K T)
    (inh : Inherited I q.graph T W) (ig : M.PairMember I ξ g W)
    (edge : M.PairMember I x y q.graph) (same : SameValue I g x y) :
    M.PairMember I x y p.graph ∧ ∃ f, M.PairMember I ξ f T ∧ SameValue I f x y := by
  obtain ⟨f,hf,eq⟩ := inh ξ g ig x y edge same
  have ⟨_,_,yc⟩ := eq
  have yr := (fam.2.2 ξ f hf).1.input_mem_of_pairMember yc
  exact ⟨((le.2 y yr).1 x).mp edge,f,hf,eq⟩

variable {Z : M.Models ZFC} (params : Prep.Parameters (pairs Z) ω θ L E)
  (h : p.Valid (pairs Z) ω θ L) (h' : q.Valid (pairs Z) ω θ L)
  (le : q.Extends (pairs Z) p) (fam : Family (pairs Z) ω E p.length p.records K T)
include params h h' le fam

/-- Extend every old column and start any new columns simultaneously.
Uniformization over the internal support J keeps the entire table in M. -/
theorem extend_family (sub : M.MemberSubset K J) :
    ∃ W, Family (pairs Z) ω E q.length q.records J W ∧ Preserves (pairs Z) p.length T W ∧
      Inherited (pairs Z) q.graph T W := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct zf I q.length ω
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet zf X
  have bound g (fn : M.IsSetFunctionFromTo I g q.length ω) : M.mem g Y := by
    apply (pow g).mpr
    intro t tg
    obtain ⟨a,b,code⟩ := fn.1.1 t tg
    have edge : M.PairMember I a b g := ⟨t,code,tg⟩
    exact (prod t).mpr ⟨a,fn.input_mem_of_pairMember edge,b,fn.output_mem_of_pairMember edge,code⟩
  let ρ := ((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push E).push p.length).push q.length).push
    q.graph).push q.records).push T
  let φ : BinarySchema 7 :=
    {code := closedₛ (choose_m kpair_convention_l (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read i g : φ.denote ρ i g ↔ Choose I ω E p.length q.length q.graph q.records T i g :=
    readₛ choose_sat_l I Z.1 ..
  have total i (_ : M.mem i J) : ∃ g, M.mem g Y ∧ φ.denote ρ i g := by
    by_cases occurs : ∃ f, M.PairMember I i f T
    · obtain ⟨f,hf⟩ := occurs
      obtain ⟨fn,om⟩ := fam.2.2 i f hf
      obtain ⟨g,gn,rest,proper,all⟩ := extend_column params h h' le fn om
      exact ⟨g,bound g gn,(read i g).mpr ⟨gn,fun t _ U row => all t U (.inr row),
        .inl ⟨f,hf,rest,proper⟩⟩⟩
    · obtain ⟨g,gn,proper,fin⟩ := (lemmaThree_i params h').1
      exact ⟨g,bound g gn,(read i g).mpr ⟨gn,
        fun t _ U row => fin.omits zf params t U (.inr row),.inr ⟨occurs,proper⟩⟩⟩
  obtain ⟨W,wf,chosen⟩ := ZFC.uniformize_formula_l I Z φ ρ total
  have pick i g (ig : M.PairMember I i g W) := (read i g).mp (chosen i g ig)
  refine ⟨W,⟨wf.1,wf.2.1,fun i g ig => ⟨(pick i g ig).1,(pick i g ig).2.1⟩⟩,?_,?_⟩
  · intro i f hf
    obtain ⟨g,_,ig⟩ := wf.2.2 i (sub i ((fam.2.1 i).mpr ⟨f,hf⟩))
    obtain ⟨v,iv,rest,_⟩ := (pick i g ig).2.2.resolve_right fun no => no.1 ⟨f,hf⟩
    exact ⟨g,ig,fam.1.2 i v f iv hf ▸ rest⟩
  · intro i g ig x y edge eq
    obtain ⟨f,hf,rest,proper⟩ := (pick i g ig).2.2.resolve_right (fun a => a.2 x y edge eq)
    have yr : M.mem y p.length := Classical.byContradiction fun ny => proper x y ny edge eq
    have xr := (params.lambda.1.mem h.1).transitive y yr x (h'.ladders.1 x y edge).2.1
    obtain ⟨c,xc,yc⟩ := eq
    exact ⟨f,hf,c,(rest.2 x c).mpr ⟨xr,xc⟩,(rest.2 y c).mpr ⟨yr,yc⟩⟩

end Erdos739.Direct
