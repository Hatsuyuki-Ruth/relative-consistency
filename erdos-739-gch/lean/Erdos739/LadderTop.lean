module

public import Erdos739.BranchDecision

@[expose] public section

/-! # Spacing at a successor step of §6

Both a selected step and an unused step choose a top t with label
strictly above the old graph length. In particular, none of its earlier
neighbours lies in the old graph. -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
  {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {setup : Setup M} {p q s h₀ : State M} {A A' : Q.State M}
  {α β γ ξ ζ η ρ ω θ L E B R H τ b T S P J D N K G F W X Y U V : M.Domain}
  {i j k a c f g u v l x y t e m n w d z π σ δ one old new : M.Domain}
  {root start tags slots Λ : M.Domain} {r r' : Request M}

theorem one_exists (ok : setup.Valid Z) :
    ∃ one, M.SuccessorOf one setup.z ∧ M.mem one setup.ω ∧ ¬ M.mem one setup.E := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨z,empty,zw⟩ := ok.params.omega.1.1
  have ez := Z.1.eq_of_same_members z setup.z (fun x => iff_of_false (empty x) (ok.zero x))
  subst z
  obtain ⟨one,succ,ow⟩ := ok.params.omega.1.2 setup.z zw
  refine ⟨one,succ,ow,fun even => ?_⟩
  have oz := (Descriptive.gm_even_successor_l (pairs Z) zf ok.params.omega zw succ).mp
    ((ok.params.even one).mp even).2
  exact oz ⟨setup.z,zw,(ZF.ordinalAddition_zero_iff zf (pairs Z) empty).mpr rfl⟩

def Above (ρ t : M.Domain) (A : Q.State M) : Prop :=
  ∃ l, M.mem ρ l ∧ Entry_d M t l A.labels

theorem Above.spacing (top : Above ρ t A) (ok : setup.Valid Z)
    (ha : A.Valid (pairs Z) setup.ω setup.θ setup.L) :
    M.mem t A.length ∧ M.mem ρ t ∧ ¬ M.mem t ρ ∧ ¬ Q.Exceptional (pairs Z) A.graph ρ t := by
  obtain ⟨l,rl,tl⟩ := top
  have o := ok.params.lambda.1.mem ha.1
  obtain ⟨ta,lt⟩ := ha.tops.label o tl
  have ot := o.mem ta
  have rt := ot.transitive l lt ρ rl
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z))
  refine ⟨ta,rt,fun tr => irr t (ot.transitive ρ rt t tr),?_⟩
  rintro ⟨_,x,xr,xt⟩
  obtain ⟨_,_,k,kx,tk⟩ := ha.ladders.1 x t xt
  have eq := ha.tops.2.2.1.2 t k l tk tl
  subst k
  exact irr l ((ot.mem lt).transitive ρ rl l ((ot.mem rt).transitive x xr l kx))

/-- A selected extension supplies both the new graph and the common
support. The even-value conclusion refers to the old support. -/
theorem selected (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (graph : GraphTables M B setup.z T S) (tag : r.Tagged (pairs Z) tags m)
    (vr : Below_d M B R setup.z v root) (pv : p.Code v) :
    ∃ e t, ∃ q : State M, q.Code e ∧ q.Valid (pairs Z) setup H α ∧
      q.Extends (pairs Z) p ∧ Below_d M B R setup.z e v ∧ Above p.graph.length t q.graph ∧
      r.Witness (pairs Z) B R setup.z b τ P setup.L slots t e ∧
      ∀ ξ, M.mem ξ p.support → ∃ F k, Entry_d M ξ F q.table ∧
        M.mem k setup.E ∧ Entry_d M t k F := by
  obtain ⟨p',p'v,hp⟩ := O.unpack vr.1 vr.2.1
  have eq := pv.unique p'v
  subst p'
  obtain ⟨e,t,l,ev,occ,lt,wit,even⟩ := data.positive tag vr pv hp.graph.1
  obtain ⟨q,qe,hq⟩ := O.unpack ev.1 ev.2.1
  refine ⟨e,t,q,qe,hq,O.le ok qe pv ev.2.2,ev,⟨l,lt,((graph e ev.1 ev.2.1 q qe).2 t l).mp occ⟩,
    wit,?_⟩
  intro ξ xp
  obtain ⟨k,ke,_,_,_,F,tri,hf,tk⟩ := even ξ xp
  obtain ⟨_,code,_⟩ := qe
  exact ⟨F,k,(tri.unique code).2.2 ▸ hf,ke,tk⟩

/-- At an unused step we only need the common graph extension. -/
theorem unused (ok : setup.Valid Z) (hp : p.Valid (pairs Z) setup H α) :
    ∃ q : State M, q.Valid (pairs Z) setup H α ∧ q.Extends (pairs Z) p ∧
      q.support = p.support ∧ ∃ t, Above p.graph.length t q.graph := by
  obtain ⟨A,ha,le,l,t,_,lt,_,_,lab⟩ := hp.graph.add_top ok.params hp.graph.1
  obtain ⟨q,hq,ext,same,supp⟩ := hp.enlarge ok ha le (fun _ => id) hp.sub hp.small
  exact ⟨q,hq,ext,supp,t,l,lt,same.symm ▸ lab⟩

end Erdos739.Direct.Ladder
