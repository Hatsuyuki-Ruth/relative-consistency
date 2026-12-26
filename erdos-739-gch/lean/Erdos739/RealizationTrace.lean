module

public import Erdos739.RealizationStep

@[expose] public section

/-! # Internal histories indexed by the order type of the support -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {𝒞 : OrderedPairConvention}
  {α β ξ η θ B R π δ F f N G K i j v : M.Domain}

section
variable (I : 𝒞.Interpretation M)

/-- N sends a supported stage ξ to its rank i. At step i the result
has no columns above ξ. Reserve the cut before any further decision. -/
set_predicate Move / move_m[𝒞] (θ B R z b N₀ π δ F f N ρ A L D G v) in M using I :=
  ⟪v ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(v,z) ∧
    (∀ j w, entry_sat_l(j,w,G) → entry_sat_l(v,w,R)) ∧
    ∃ i ξ, Formula.satisfies_isDomain_iff(i,G) ∧ entry_sat_l(ξ,i,N) ∧
      (∀ k, Fusion.CutPoint(G,i,k) → Fusion.Reserved(v,k)) ∧
      ∃ β A' P' D' K' T, Pack(v,β,A',P',D',K',T) ∧ Q.Stronger(β,A',P',D',ρ,A,L,D) ∧
        (∀ ζ ∈ K', ζ ∈ ξ ∨ Formula.satisfies_extensionalEq_iff_eq(ζ,ξ)) ∧
        Installed(θ,B,R,z,b,N₀,π,δ,F,f,v,T,ξ)⟫

end

def Trace (Z : M.Models ZFC) (setup : Setup M) (B R π δ F f N : M.Domain)
    (A : Q.State M) (G i : M.Domain) : Prop :=
  M.IsRecursiveSequence (pairs Z) (Move (pairs Z) setup.θ B R setup.z setup.b setup.N π δ
    F f N A.length A.graph A.labels A.records) G i

/-- The order type of the trace may exceed θ. The rank
bijection still bounds its cardinality by θ. -/
structure RankCut (Z : M.Models ZFC) (α K N β η i : M.Domain) : Prop where
  rank : Or_subset_rank_d (pairs Z) K β N
  sub : M.MemberSubset η α
  ord : M.IsOrdinal η
  initial : M.MemberSubset i β
  exactCut : ∀ {ξ j}, Entry_d M ξ j N → (M.mem j i ↔ M.mem ξ η)

theorem rank_cut (oa : M.IsOrdinal α) (ka : M.MemberSubset K α)
    (rank : Or_subset_rank_d (pairs Z) K β N) (xi : Entry_d M ξ i N) :
    RankCut Z α K N β ξ i := by
  have fn := rank.2.1.1.1
  have xa := ka ξ (fn.input_mem_of_pairMember xi)
  refine ⟨rank,oa.transitive ξ xa,oa.mem xa,rank.1.transitive i
    (fn.output_mem_of_pairMember xi),?_⟩
  intro ζ j zj
  refine (rank.2.2 ξ i xi j).trans ⟨?_,fun zx => ⟨ζ,fn.input_mem_of_pairMember zj,zx,zj⟩⟩
  rintro ⟨v,_,vx,vj⟩
  exact rank.2.1.1.2 v ζ j vj zj ▸ vx

theorem rank_full (oa : M.IsOrdinal α) (ka : M.MemberSubset K α)
    (rank : Or_subset_rank_d (pairs Z) K β N) :
    RankCut Z α K N β α β :=
  ⟨rank,fun _ => id,oa,fun _ => id,fun e =>
    iff_of_true (rank.2.1.1.1.output_mem_of_pairMember e)
      (ka _ (rank.2.1.1.1.input_mem_of_pairMember e))⟩

theorem RankCut.small (cut : RankCut Z α K N β η i)
    (bound : M.CardinalLessOrEqual (pairs Z) K θ) : M.CardinalLessOrEqual (pairs Z) i θ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection zf (pairs Z) cut.rank.2.1
  obtain ⟨_,inj⟩ := bound
  exact Prep.restrict_bound zf cut.initial (ZF.exists_compositionInjection zf (pairs Z) inv.1 inj)

namespace Trace
variable (trace : Trace Z setup B R π δ F f N A G i)
include trace

theorem read (jv : Entry_d M j v G) :
    M.mem v B ∧ v ≠ setup.z ∧
    (∀ l w, M.mem l j → Entry_d M l w G → Entry_d M v w R) ∧
    (∀ k, Fusion.CutPoint G j k → Fusion.Reserved v k) ∧
    ∃ ξ, ∃ p : State M, Entry_d M ξ j N ∧ p.Code v ∧ p.graph.Extends (pairs Z) A ∧
      (∀ ζ, M.mem ζ p.support → M.mem ζ ξ ∨ ζ = ξ) ∧
      Installed (pairs Z) setup.θ B R setup.z setup.b setup.N π δ F f v p.table ξ := by
  have ji := (trace.1.2.2 j).mpr ⟨v,jv⟩
  obtain ⟨g,rest,vb,vn,prev,l,ξ,dom,xl,blank,ρ,A',P',D',K',T,code,graph,bound,ins⟩ :=
    trace.2 j ji v jv
  have eq := dom.eq Z.1 (rest.isDomainOf trace.1.2.2 (trace.1.1.transitive j ji))
  subst l
  exact ⟨vb,vn,fun m w mj mw => prev m w ((rest.2 m w).mpr ⟨mj,mw⟩),
    fun k cut => blank k (cut.restrict rest),ξ,⟨⟨ρ,A',P',D'⟩,K',T⟩,xl,code,graph,bound,ins⟩

end Trace

end Erdos739.Direct.Ladder
