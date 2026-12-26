module

public import Erdos739.DirectOrder

@[expose] public section

/-!
# Internal recursion through the direct orders

The name table N is a parameter. Construct the stage at α from the
sequence of orders at indices below α, using the same definition at
successors and limits. No correctness assumptions on the names are
needed for the order and projection laws.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ : M.Domain}

theorem AtStage.unique (fn : M.IsSetFunction (pairs Z) H)
    (a : AtStage H ξ B R) (c : AtStage H ξ K T) : B = K ∧ R = T := by
  obtain ⟨u,iu,code⟩ := a
  obtain ⟨v,iv,other⟩ := c
  have eq := fn.2 ξ u v iu iv
  subst v
  exact kpair_injective_l M code other

theorem State.Valid.change_history (hp : p.Valid I d H α)
    (earlier : ∀ ξ, M.mem ξ α → ∀ B R, AtStage K ξ B R → AtStage H ξ B R) :
    p.Valid I d K α := by
  refine ⟨hp.graph,hp.sub,hp.small,hp.family,?_⟩
  intro i f hf x y edge same B R τ stage
  exact hp.rule i f hf x y edge same B R τ (earlier i (hp.idx hf) B R stage)

theorem Stage.change_history (O : Stage I d H α B R)
    (same : ∀ ξ, M.mem ξ α → ∀ X Y, AtStage H ξ X Y ↔ AtStage K ξ X Y) :
    Stage I d K α B R := by
  refine ⟨fun x => (O.1 x).trans (or_congr ?_ Iff.rfl),O.2⟩
  rw [positive_iff (d := d),positive_iff (d := d)]
  exact ⟨fun ⟨p,k,h⟩ => ⟨p,k,h.change_history fun i hi X Y => (same i hi X Y).mpr⟩,
    fun ⟨p,k,h⟩ => ⟨p,k,h.change_history fun i hi X Y => (same i hi X Y).mp⟩⟩

theorem Stage.from_prefix (O : Stage (pairs Z) d K α B R)
    (rest : M.IsRestrictionOf (pairs Z) K H α) : Stage (pairs Z) d H α B R := by
  apply O.change_history
  intro i ia X Y
  exact ⟨fun ⟨t,it,code⟩ => ⟨t,((rest.2 i t).mp it).2,code⟩,
    fun ⟨t,it,code⟩ => ⟨t,(rest.2 i t).mpr ⟨ia,it⟩,code⟩⟩

section
variable (J : 𝒞.Interpretation M)

/-- The next value is the pair of the carrier and the relation. -/
set_predicate Next / next_m[𝒞] (ω θ L E z b N K t) in M using J :=
  ⟪∃ α B R, Formula.satisfies_isDomain_iff(α,K) ∧
    Presents(ω,θ,L,E,z,b,N,K,α,B,R) ∧ kpair0_sat_l(t,B,R)⟫

end

/-- One function of the ground model contains every order up to and
including Λ. The displayed stage equations may use the full H because
the condition at α only queries H below α. -/
structure Tower (Z : M.Models ZFC) (d : Setup M) (Λ H : M.Domain) : Prop where
  seq : ∃ γ, M.SuccessorOf γ Λ ∧ M.IsSequenceOfLength (pairs Z) H γ
  has : ∀ α, α = Λ ∨ M.mem α Λ → ∃ B R, AtStage H α B R ∧ Stage (pairs Z) d H α B R

theorem Tower.sound (tower : Tower Z d Λ H) (stage : AtStage H α B R) :
    Stage (pairs Z) d H α B R := by
  obtain ⟨γ,s,seq⟩ := tower.seq
  have ag := (seq.2.2 α).mpr (by obtain ⟨t,it,_⟩ := stage; exact ⟨t,it⟩)
  have le := ((s α).mp ag).elim Or.inr fun eq => .inl (Z.1.eq_of_same_members α Λ eq)
  obtain ⟨C,S,slot,O⟩ := tower.has α le
  obtain ⟨rfl,rfl⟩ := AtStage.unique seq.2.1 stage slot
  exact O

theorem recursive_orders (ok : d.Valid Z) (ol : M.IsOrdinal Λ) :
    ∃ H, Tower Z d Λ H := by
  have zf := ZFC.models_zf_l Z
  let J := pairs Z
  let ρ := ((((((⟨fun _ => d.ω,fun _ => d.ω⟩ : Env M 1).push d.θ).push d.L).push d.E).push
    d.z).push d.b).push d.N
  let op : BinarySchema 7 := {code := closedₛ (next_m kpair_convention_l (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read K t : op.denote ρ K t ↔ Next J d.ω d.θ d.L d.E d.z d.b d.N K t :=
    readₛ next_sat_l J Z.1 ..
  have total : M.IsClassFunctionOnTransfiniteSequences J (op.denote ρ) := by
    rintro K ⟨α,_,_,dom⟩
    obtain ⟨B,R,O⟩ := stage_exists zf J d ok.params.lambda.1 K α
    obtain ⟨t,code⟩ := J.total B R
    refine ⟨t,(read K t).mpr ⟨α,B,R,dom,O,code⟩,fun u hu => ?_⟩
    obtain ⟨a,X,Y,da,A,pair⟩ := (read K u).mp hu
    have eq := da.eq Z.1 dom
    subst a
    obtain ⟨rfl,rfl⟩ := O.unique Z.1 A
    exact kpair_unique_l M Z.1 pair code
  obtain ⟨γ,og,s⟩ := KP.ordinal_successor_l (ZF.modelsKP zf) ol
  obtain ⟨H,seq,step⟩ := ZF.recursiveSequence_exists zf J ρ op total og
  refine ⟨H,⟨γ,s,seq⟩,fun α le => ?_⟩
  have ag : M.mem α γ := le.elim (fun eq => eq.symm ▸ s.predecessor_mem)
    (fun lt => (s α).mpr (.inl lt))
  obtain ⟨t,it⟩ := (seq.2.2 α).mp ag
  obtain ⟨K,rest,val⟩ := step α ag t it
  obtain ⟨a,B,R,dom,O,pair⟩ := (read K t).mp val
  have eq := dom.eq Z.1 (rest.isDomainOf seq.2.2 (og.transitive α ag))
  subst a
  exact ⟨B,R,⟨t,it,pair⟩,Stage.from_prefix (d := d) O rest⟩

end Erdos739.Direct
