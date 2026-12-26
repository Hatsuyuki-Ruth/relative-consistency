module

public import Erdos739.LadderRound

@[expose] public section

/-! # The simultaneous successor construction of §6

Select a full pair with a due request if one exists. All the other
histories are updated by replacement over the same set of full pairs.
A single extension dictionary suffices for the entire step. -/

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
variable {C₀ C₁ F₀ V₀ K₀ R₀ B₀ T₀ U₀ f₀ u₀ a₀ b₀ δ₀ flag : M.Domain}

theorem successor
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (graph : GraphTables M B setup.z T S)
    (map : Prep.Certified M B R setup.z b start τ setup.L setup.θ)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (diamond : FunctionalDiamond (pairs Z) D setup.θ) (pair : Pairing (pairs Z) setup.θ J)
    (all : Paths Z P setup.θ X)
    (layer : Layer Z setup H α B R π root X i A K V)
    (it : M.mem i setup.θ) (succ : M.SuccessorOf j i)
    (os : M.SuccessorOf one setup.z) (ow : M.mem one setup.ω) (odd : ¬ M.mem one setup.E) :
    ∃ t A' K₀ V₀, Round Z setup H α B R b τ P π tags J D root X i j one A K V t A' K₀ V₀ := by
  have ok := base.toValid
  have ij : M.MemberSubset i j := fun x xi => (succ x).mpr (.inl xi)
  by_cases choose : ∃ g v U r m, RowAt V g v U ∧ Due Z P setup.L setup.θ tags J D i g v r m
  · obtain ⟨g,v,L₀,r,m,ref,due⟩ := choose
    obtain ⟨⟨a₀,ag⟩,hv⟩ := layer.profile all ref
    obtain ⟨w,cw,wr⟩ := layer.below ref
    obtain ⟨e,t,q,qe,hq,ext,ew,top,wit,even⟩ := selected data O ok graph due.2.2.1 wr cw
    obtain ⟨W,V₀,move⟩ := advance layer all ok oa ref hq ext top ow one
    have on : one ≠ setup.z := fun eq =>
      ok.zero setup.z (show M.mem setup.z setup.z from eq ▸ os.predecessor_mem)
    have er := below_trans_l O.order data.below.1 ew wr
    have eb := below_trans_l O.order map.base (below_trans_l O.order map.below.1 er data.below) map.below
    have next := move.layer O data.below.1 ij
    refine ⟨t,q.graph,q.support,V₀,next,top,ext.1,ext.support (layer.legal ref) hq,
      fun prev row => move.extends_row row prev,?_,?_,?_⟩
    · intro f u U row ξ l c k F lab lc lk xF tc B' R' σ slot xs
      obtain ⟨_,_,_,cut,step⟩ := move.spliced row
      obtain ⟨a,af⟩ := (next.profile all row).1
      exact (step.answer O base oa tower names data profiles qe map.base eb it due.2.2.2.1
        due.2.1 wit (cut.active on) odd af lab lc lk xF tc slot xs).2
    · intro f u U ξ F c row xk xF tc
      obtain ⟨_,_,_,_,step⟩ := move.spliced row
      exact step.limited even xk xF tc
    · intro f u U r' n row hit
      obtain ⟨⟨a,af⟩,hu⟩ := next.profile all row
      obtain ⟨eq,pf,ans⟩ := hit.agree data profiles diamond pair af hu ag hv due
      have same := move.follows on row pf ans
      subst U r'
      exact ⟨e,qe,wit.1⟩
  · obtain ⟨g,v,L₀,ref⟩ := layer.some_row all ok profiles
    obtain ⟨q,hq,ext,_,t,top⟩ := unused ok (layer.legal ref)
    obtain ⟨W,V₀,move⟩ := advance layer all ok oa ref hq ext top ow setup.z
    refine ⟨t,q.graph,q.support,V₀,move.layer O data.below.1 ij,top,ext.1,
      ext.support (layer.legal ref) hq,fun prev row => move.extends_row row prev,?_,?_,?_⟩
    · intro f u U row ξ l c k F _ lc _ xF tc
      obtain ⟨_,_,prev,_⟩ := move.spliced row
      obtain ⟨a,af⟩ := (layer.profile all prev).1
      have ce := (profiles.1.row af).output_mem_of_pairMember lc
      exact (odd (move.idle_value row xF tc ▸ ce)).elim
    · exact fun row _ xF tc => .inl (move.idle_value row xF tc)
    · intro f u U r m row due
      obtain ⟨T,_,prev,_⟩ := move.spliced row
      exact (choose ⟨f,u,T,r,m,prev,due⟩).elim

end Erdos739.Direct.Ladder
