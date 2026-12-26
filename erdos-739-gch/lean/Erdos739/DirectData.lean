module

public import Erdos739.DirectSplice
public import Erdos739.QStage

@[expose] public section

/-!
# Section 4. Coding the direct forcing orders

A condition consists of a Q condition, its support and its family of
columns. All stages use the same codes. The graph and all its blanks
are kept when the support is restricted. H pairs each earlier order's
carrier with its order relation. N lists the chosen names.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}

structure State (M : Structure.{u}) where
  graph : Q.State M
  support : M.Domain
  table : M.Domain

structure Setup (M : Structure.{u}) where
  ω : M.Domain
  θ : M.Domain
  L : M.Domain
  E : M.Domain
  z : M.Domain
  b : M.Domain
  N : M.Domain

structure Setup.Valid (Z : M.Models ZFC) (d : Setup M) : Prop where
  params : Prep.Parameters (pairs Z) d.ω d.θ d.L d.E
  zero : ∀ x, ¬ M.mem x d.z

set_predicate Pack / pack_m (x ρ A P D K T) in M :=
  ⟪∃ u, Prep.Triple(x,u,K,T) ∧ Q.Pack(u,ρ,A,P,D)⟫

set_predicate AtStage / atStage_m (H ξ B R) in M :=
  ⟪∃ t, entry_sat_l(ξ,t,H) ∧ kpair0_sat_l(t,B,R)⟫

/-- Dense common decisions express equality of two entries without
requiring an immediate decision of their common value. -/
set_predicate Decide / decide_m (B R z b τ x y v) in M :=
  ⟪∃ w, below_sat_l(B,R,z,w,v) ∧ AgreesAt(B,R,z,b,τ,x,y,w)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Refines / refines_m[𝒞] (y x) in M using I :=
  ⟪∃ σ F S G J W ρ A P D K T,
    Pack(y,σ,F,S,G,J,W) ∧ Pack(x,ρ,A,P,D,K,T) ∧
    Q.Stronger(σ,F,S,G,ρ,A,P,D) ∧ Preserves(ρ,T,W)⟫

/-- v extends the displayed data below ξ. Only the old columns at
indices strictly less than ξ are compared. -/
set_predicate BelowCut / belowCut_m[𝒞] (ξ ρ A P D T v) in M using I :=
  ⟪∃ σ F S G J W, Pack(v,σ,F,S,G,J,W) ∧
    Q.Stronger(σ,F,S,G,ρ,A,P,D) ∧ PreservesBelow(ρ,ξ,T,W)⟫

/-- Equation (4) written against the earlier order. The cone is described
by comparing data directly. This makes the restriction to an earlier
stage local. Its equivalence to density there is proved in DirectDecision. -/
set_predicate Rule / rule_m[𝒞] (z b N H ρ A P D T) in M using I :=
  ⟪∀ ξ f, pairIn(ξ,f,T) → ∀ x y, pairIn(x,y,A) → SameValue(f,x,y) →
    ∀ B R τ, AtStage(H,ξ,B,R) → entry_sat_l(ξ,τ,N) →
      ∀ v ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(v,z) →
        BelowCut(ξ,ρ,A,P,D,T,v) → Decide(B,R,z,b,τ,x,y,v)⟫

set_predicate Legal / legal_m[𝒞] (ω θ L E z b N H α ρ A P D K T) in M using I :=
  ⟪Q.Legal(ω,θ,L,ρ,A,P,D) ∧ K ⊆ α ∧ embedsInto(K,θ) ∧ Family(ω,E,ρ,D,K,T) ∧
    Rule(z,b,N,H,ρ,A,P,D,T)⟫

set_predicate Positive / positive_m[𝒞] (ω θ L E z b N H α x) in M using I :=
  ⟪∃ ρ A P D K T, Pack(x,ρ,A,P,D,K,T) ∧ Legal(ω,θ,L,E,z,b,N,H,α,ρ,A,P,D,K,T)⟫

set_predicate Restricts / restricts_m[𝒞] (β x y) in M using I :=
  ⟪∃ ρ A P D K T J W, Pack(x,ρ,A,P,D,K,T) ∧ Pack(y,ρ,A,P,D,J,W) ∧
    Formula.satisfies_isRestriction_iff(W,T,β)⟫

end

namespace State

def Code (p : State M) (x : M.Domain) : Prop :=
  Pack x p.graph.length p.graph.graph p.graph.labels p.graph.records p.support p.table

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Valid (d : Setup M) (H α : M.Domain) (p : State M) : Prop :=
  Legal I d.ω d.θ d.L d.E d.z d.b d.N H α p.graph.length p.graph.graph
    p.graph.labels p.graph.records p.support p.table

def Extends (q p : State M) : Prop :=
  q.graph.Extends I p.graph ∧ Preserves I p.graph.length p.table q.table

def Cut (β : M.Domain) (p q : State M) : Prop :=
  p.graph = q.graph ∧ M.IsRestrictionOf I q.table p.table β

def Respects (d : Setup M) (H : M.Domain) (p : State M) : Prop :=
  Rule I d.z d.b d.N H p.graph.length p.graph.graph p.graph.labels p.graph.records p.table

end State

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}

theorem State.code_exists (Z : M.Models ZF) (p : State M) : ∃ x, p.Code x := by
  obtain ⟨a, ha⟩ := p.graph.code_exists Z
  obtain ⟨x, hx⟩ := Prep.Triple.exists Z a p.support p.table
  exact ⟨x,a,hx,ha⟩

theorem State.Code.unique (hx : p.Code x) (kx : q.Code x) : p = q := by
  obtain ⟨_,c,h⟩ := hx
  obtain ⟨_,v,k⟩ := kx
  cases p
  cases q
  obtain ⟨rfl,rfl,rfl⟩ := c.unique v
  have eq := Q.State.Code.unique h k
  cases eq
  rfl

theorem State.Code.eq (e : Extensional M) (hx : p.Code x) (hy : p.Code y) : x = y := by
  obtain ⟨_,c,_,a₁,a₂⟩ := hx
  obtain ⟨_,v,_,b₁,b₂⟩ := hy
  have eq := kpair_unique_l M e a₁ (b₂.eq e a₂ ▸ b₁)
  subst_vars
  exact c.eq e v

theorem State.Code.nz (hx : p.Code x) (empty : ∀ a, ¬ M.mem a z) : x ≠ z := by
  obtain ⟨_,⟨_,⟨s,_,_,_,pair⟩,_⟩,_⟩ := hx
  exact fun eq => empty s (eq ▸ (pair s).mpr (.inl rfl))

theorem positive_iff :
    Positive I d.ω d.θ d.L d.E d.z d.b d.N H α x ↔
      ∃ p : State M, p.Code x ∧ p.Valid I d H α := by
  constructor
  · rintro ⟨ρ,A,P,D,K,T,hx,ok⟩
    exact ⟨⟨⟨ρ,A,P,D⟩,K,T⟩,hx,ok⟩
  · rintro ⟨p,hx,ok⟩
    exact ⟨_,_,_,_,_,_,hx,ok⟩

theorem refines_iff (qy : q.Code y) (px : p.Code x) :
    Refines I y x ↔ q.Extends I p := by
  constructor
  · rintro ⟨σ,F,S,G,J,W,ρ,A,P,D,K,T,ky,kx,le⟩
    have eqy := qy.unique (q := ⟨⟨σ,F,S,G⟩,J,W⟩) ky
    have eqx := px.unique (q := ⟨⟨ρ,A,P,D⟩,K,T⟩) kx
    subst p q
    exact le
  · exact fun le => ⟨_,_,_,_,_,_,_,_,_,_,_,_,qy,px,le⟩

theorem restricts_iff (px : p.Code x) (qy : q.Code y) :
    Restricts I β x y ↔ p.Cut I β q := by
  constructor
  · rintro ⟨ρ,A,P,D,K,T,J,W,kx,ky,rest⟩
    have eqx := px.unique (q := ⟨⟨ρ,A,P,D⟩,K,T⟩) kx
    have eqy := qy.unique (q := ⟨⟨ρ,A,P,D⟩,J,W⟩) ky
    subst p q
    exact ⟨rfl,rest⟩
  · rintro ⟨eq,rest⟩
    cases p
    cases q
    cases eq
    exact ⟨_,_,_,_,_,_,_,_,px,qy,rest⟩

end Erdos739.Direct
