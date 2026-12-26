module

public import Erdos739.ClassificationPartition

@[expose] public section

/-! # The permanent root and the temporary columns of §5

First include the domain of the permanent labelling and extend the graph
past the common bound. Then use a temporary labelling on each stronger
condition to impose even values on its other columns. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}

namespace Partition
variable (h : Partition Z setup B R b τ P S α start root γ π tags)
  (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
include h O

theorem strengthen (sb : M.mem start B) (vr : Below_d M B R setup.z v root) :
    Partition Z setup B R b τ P S α start v γ π tags :=
  ⟨below_trans_l O.order sb vr h.below,h.label,h.bound,h.index,h.unique,h.decode,
    fun r valid neg w wv => h.negative r valid neg w (below_trans_l O.order h.below.1 wv vr),
    fun r m tag w σ c wv => h.positive r m tag w σ c (below_trans_l O.order h.below.1 wv vr)⟩

include ok

theorem cover (sb : M.mem start B) :
    ∃ v, Partition Z setup B R b τ P S α start v γ π tags ∧
      ∃ q : State M, q.Code v ∧ M.mem γ q.graph.length ∧
        ∀ ξ j, Entry_d M ξ j π → M.mem ξ q.support := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨p,pr,hp⟩ := O.unpack h.below.1 h.below.2.1
  obtain ⟨a,ha,le,ga⟩ := hp.graph.past zf (Q.length_limit ok.params) h.bound
  obtain ⟨K,dom,sub,inj⟩ := h.label.domain
  obtainₛ A,both := ⟪p.support ∪ K⟫
  have small := ZF.infinite_union_two_l (pairs Z) zf ok.params.omega ok.params.infinite
    hp.small ⟨π,inj⟩ both
  have aa : M.MemberSubset A α := fun x hx => ((both x).mp hx).elim (hp.sub x) (sub x)
  obtain ⟨q,hq,ext,eq,same⟩ := hp.enlarge ok ha le (fun x hx => (both x).mpr (.inl hx)) aa small
  obtain ⟨v,qv⟩ := q.code_exists zf
  refine ⟨v,h.strengthen O sb (O.below ok qv hq pr hp ext),q,qv,eq.symm ▸ ga,?_⟩
  intro ξ j e
  rw [same]
  exact (both ξ).mpr (.inr ((dom ξ).mpr ⟨j,e⟩))

/-- The single profile in (6) enforces evenness on all temporarily
labelled columns simultaneously. The common ladder construction
uses only the permanent labels. -/
theorem witness (rows : Rows (pairs Z) P setup.L setup.θ setup.E)
    (tag : r.Tagged (pairs Z) tags m) (vr : Below_d M B R setup.z v root)
    {p : State M} (pv : p.Code v) (cl : M.mem c setup.L) :
    ∃ u t l, Below_d M B R setup.z u v ∧ Occurs S u t l ∧ M.mem c l ∧
      Evidence (pairs Z) B R setup.z b τ P setup.L setup.N π r.d r.s r.w r.k t u ∧
      ∀ ξ, M.mem ξ p.support →
        ∃ k, M.mem k setup.E ∧ ColumnValue u ξ t k := by
  obtain ⟨q,qv,hq⟩ := O.unpack vr.1 vr.2.1
  have eq := pv.unique qv
  subst q
  obtain ⟨σ,lab,above,dom⟩ := h.label.extend ok.params (h.index tag).2 hq.sub hq.small
  obtain ⟨u,t,l,uv,occ,lt,ev⟩ := h.positive r m tag v σ c vr lab above cl
  refine ⟨u,t,l,uv,occ,lt,ev.restrict above.1,?_⟩
  intro ξ xp
  obtain ⟨j,e⟩ := (dom ξ).mpr (.inr xp)
  obtain ⟨a,_,f,af,_,all⟩ := ev.2.1
  obtain ⟨k,ke,jk⟩ := (rows.row af).2.2 j (lab.2.1 ξ j e).2
  exact ⟨k,ke,all ξ j e k jk⟩

end Partition

end Erdos739.Direct.Classification
