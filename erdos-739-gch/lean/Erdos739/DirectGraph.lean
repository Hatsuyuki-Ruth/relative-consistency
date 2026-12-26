module

public import Erdos739.DirectDecision

@[expose] public section

/-! # Forgetting the columns gives a complete projection to Q -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {C S F w π : M.Domain}

def GraphMap (M : Structure.{u}) (B z π : M.Domain) : Prop :=
  ∀ x, M.mem x B → x ≠ z → ∀ p : State M, p.Code x → ∀ a, Entry_d M x a π ↔ p.graph.Code a

def GraphTables (M : Structure.{u}) (B z T S : M.Domain) : Prop :=
  ∀ x, M.mem x B → x ≠ z → ∀ p : State M, p.Code x →
    (∀ a t, Occurs T x a t ↔ Entry_d M a t p.graph.graph) ∧
    (∀ t k, Occurs S x t k ↔ Entry_d M t k p.graph.labels)

theorem graph_code_eq (e : Extensional M) {t : Q.State M} (h : t.Code x) (k : t.Code y) :
    x = y := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,f⟩ := k
  exact kpair_unique_l M e a (f.eq e b ▸ c)

namespace Stage
variable (O : Stage (pairs Z) d H α B R) (ok : d.Valid Z)
  (P : Q.Presentation (pairs Z) d.ω d.θ d.L C S w)
include O ok P

theorem graph_projection :
    ∃ π, Projection M B R d.z C S w π ∧ GraphMap M B d.z π := by
  have zf := ZFC.models_zf_l Z
  obtainₛ U, both := ⟪B ∪ C⟫
  obtainₛ π, _rel, read := ⟪x, a ∈ U | x ∈ B ∧ x ≠ d.z ∧ a ∈ C ∧
    ∃ K T, Prep.Triple(x,a,K,T)⟫ using (pairs Z)
  have map : GraphMap M B d.z π := by
    intro x xb xn p px a
    obtain ⟨q,qx,hq⟩ := O.unpack xb xn
    have eq := px.unique qx
    subst q
    obtain ⟨v,code,gv⟩ := px
    constructor
    · intro xa
      obtain ⟨_,_,_,_,_,_,_,tri⟩ := (read x a).mp xa
      exact (code.unique tri).1 ▸ gv
    · intro ga
      have eq := graph_code_eq Z.1 gv ga
      subst v
      have ac := (P.pack ga hq.graph).1
      exact (read x a).mpr ⟨(both x).mpr (.inl xb),(both a).mpr (.inr ac),xb,xn,ac,_,_,code⟩
  refine ⟨π,⟨O.order,P.order,?_,?_,?_,?_⟩,map⟩
  · intro x xb xn
    obtain ⟨p,k,_⟩ := O.unpack xb xn
    obtain ⟨v,gv⟩ := p.graph.code_exists zf
    exact ⟨v,(map x xb xn p k v).mpr gv⟩
  · intro x a xb xn xa
    obtain ⟨p,k,h⟩ := O.unpack xb xn
    exact P.pack ((map x xb xn p k a).mp xa) h.graph
  · intro x a xb xn xa y c yx yc
    obtain ⟨p,k,h⟩ := O.unpack xb xn
    obtain ⟨q,l,g⟩ := O.unpack yx.1 yx.2.1
    exact P.below ((map y yx.1 yx.2.1 q l c).mp yc) g.graph
      ((map x xb xn p k a).mp xa) h.graph (O.le ok l k yx.2.2).1
  · intro x a xb xn xa c ca
    obtain ⟨p,k,h⟩ := O.unpack xb xn
    obtain ⟨v,vc,hv⟩ := P.unpack ca.1 ca.2.1
    have le := P.le vc ((map x xb xn p k a).mp xa) ca.2.2
    obtain ⟨q,hq,ext,eq⟩ := h.change_graph ok hv le
    obtain ⟨y,qy⟩ := q.code_exists zf
    have yx := O.below ok qy hq k h ext
    exact ⟨y,yx,(map y yx.1 yx.2.1 q qy c).mpr (eq.symm ▸ vc)⟩

omit P in
theorem graph_tables :
    ∃ T F, GraphTables M B d.z T F ∧ GraphOrder Z B R d.z d.L d.θ T F ∧
      ∀ γ, M.mem γ d.L → ∀ x, Dense_d M B R d.z (Q.High F γ) x := by
  have o := ok.params.lambda.1
  obtain ⟨C,S,w,P⟩ := Q.order_exists (ZFC.models_zf_l Z) (pairs Z) d.ω d.θ o
  obtain ⟨π,proj,map⟩ := O.graph_projection ok P
  obtain ⟨T,F,tabs⟩ := P.tables proj o
  refine ⟨T,F,?_,P.graph_order proj o tabs,fun _ gl => P.high proj ok.params tabs gl⟩
  intro x xb xn p px
  obtain ⟨a,xa⟩ := proj.total x xb xn
  exact tabs x xb xn a xa p.graph ((map x xb xn p px a).mp xa)

end Stage
end Erdos739.Direct
