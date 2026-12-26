module

public import Erdos739.DirectLift

@[expose] public section

/-! # The carrier and order relation at a direct stage -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Presents / presents_m[𝒞] (ω θ L E z b N H α B R) in M using I :=
  ⟪(∀ x, x ∈ B ↔ Positive(ω,θ,L,E,z,b,N,H,α,x) ∨ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    relationSet(R) ∧ ∀ y x, pairIn(y,x,R) ↔ y ∈ B ∧ x ∈ B ∧
      (Formula.satisfies_extensionalEq_iff_eq(y,z) ∨
        (¬ Formula.satisfies_extensionalEq_iff_eq(x,z) ∧ Refines(y,x)))⟫

end

variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}

def Stage (I : 𝒞.Interpretation M) (d : Setup M) (H α B R : M.Domain) : Prop :=
  Presents I d.ω d.θ d.L d.E d.z d.b d.N H α B R

/-- A single set bounds all candidate codes at α, independently of
the names and of all the earlier orders. -/
theorem candidates (Z : M.Models ZF) (I : 𝒞.Interpretation M) (d : Setup M)
    (ol : M.IsOrdinal d.L) (α : M.Domain) :
    ∃ X, ∀ H x, Positive I d.ω d.θ d.L d.E d.z d.b d.N H α x → M.mem x X := by
  obtain ⟨G,graph⟩ := Q.positive_set Z I d.ω d.θ ol
  obtain ⟨U,support⟩ := ZF.exists_powerSet Z α
  obtain ⟨S,square⟩ := ZF.exists_cartesianProduct Z I d.L d.ω
  obtain ⟨C,cols⟩ := ZF.exists_powerSet Z S
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I α C
  obtain ⟨V,tab⟩ := ZF.exists_powerSet Z P
  obtain ⟨X,tri⟩ := Prep.triple_space Z G U V
  refine ⟨X,fun H x pos => ?_⟩
  obtain ⟨p,⟨a,code,ac⟩,h⟩ := (positive_iff (d := d)).mp pos
  have ag := (graph a).mpr (Q.positive_iff.mpr ⟨p.graph,ac,h.graph⟩)
  refine (tri x).mpr ⟨a,ag,_,(support _).mpr h.sub,_,(tab _).mpr ?_,code⟩
  intro v vt
  obtain ⟨i,f,pair⟩ := h.family.1.1 v vt
  have hf : M.PairMember I i f p.table := ⟨v,pair,vt⟩
  have fn := (h.family.2.2 i f hf).1
  refine (prod v).mpr ⟨i,h.idx hf,f,(cols f).mpr ?_,pair⟩
  intro t tf
  obtain ⟨x,c,tc⟩ := fn.1.1 t tf
  have xc : M.PairMember I x c f := ⟨t,tc,tf⟩
  exact (square t).mpr ⟨x,ol.transitive _ h.graph.1 x (fn.input_mem_of_pairMember xc),
    c,fn.output_mem_of_pairMember xc,tc⟩

theorem stage_exists (Z : M.Models ZF) (I : 𝒞.Interpretation M) (d : Setup M)
    (ol : M.IsOrdinal d.L) (H α : M.Domain) : ∃ B R, Stage I d H α B R := by
  obtain ⟨X,cover⟩ := candidates Z I d ol α
  obtainₛ C, pos := ⟪x ∈ X | Positive(d.ω,d.θ,d.L,d.E,d.z,d.b,d.N,H,α,x)⟫ using I
  obtainₛ B, ins := ⟪C ∪ {d.z}⟫
  obtainₛ R, rel, read := ⟪y, x ∈ B | y = d.z ∨ (x ≠ d.z ∧ Refines(y,x))⟫ using I
  exact ⟨B,R,fun x => (ins x).trans (or_congr ((pos x).trans
    ⟨And.right,fun h => ⟨cover H x h,h⟩⟩) Iff.rfl),rel.1,read⟩

theorem relation_eq (e : Extensional M) (a : M.IsSetRelation I T) (b : M.IsSetRelation I W)
    (same : ∀ x y, M.PairMember I x y T ↔ M.PairMember I x y W) : T = W := by
  apply e.eq_of_same_members
  intro v
  constructor
  · intro vt
    obtain ⟨x,y,vc⟩ := a v vt
    obtain ⟨w,wc,ww⟩ := (same x y).mp ⟨v,vc,vt⟩
    exact I.unique wc vc ▸ ww
  · intro vw
    obtain ⟨x,y,vc⟩ := b v vw
    obtain ⟨w,wc,wt⟩ := (same x y).mpr ⟨v,vc,vw⟩
    exact I.unique wc vc ▸ wt

theorem Stage.unique (e : Extensional M) (h : Stage I d H α B R)
    (k : Stage I d H α K T) : B = K ∧ R = T := by
  have eq := e.eq_of_same_members B K fun x => (h.1 x).trans (k.1 x).symm
  subst K
  exact ⟨rfl,relation_eq e h.2.1 k.2.1 (fun y x => (h.2.2 y x).trans (k.2.2 y x).symm)⟩

namespace Stage
variable {Z : M.Models ZFC} (O : Stage (pairs Z) d H α B R)
include O

theorem unpack (xb : M.mem x B) (xn : x ≠ d.z) :
    ∃ p : State M, p.Code x ∧ p.Valid (pairs Z) d H α :=
  positive_iff.mp (((O.1 x).mp xb).resolve_right xn)

theorem pack (ok : d.Valid Z) (px : p.Code x) (hp : p.Valid (pairs Z) d H α) :
    M.mem x B ∧ x ≠ d.z :=
  ⟨(O.1 x).mpr (.inl (positive_iff.mpr ⟨p,px,hp⟩)),px.nz ok.zero⟩

theorem le (ok : d.Valid Z) (qy : q.Code y) (px : p.Code x)
    (e : Entry_d M y x R) : q.Extends (pairs Z) p :=
  (refines_iff qy px).mp ((((O.2.2 y x).mp e).2.2.resolve_left (qy.nz ok.zero)).2)

theorem below (ok : d.Valid Z) (qy : q.Code y) (hq : q.Valid (pairs Z) d H α)
    (px : p.Code x) (hp : p.Valid (pairs Z) d H α) (le : q.Extends (pairs Z) p) :
    Below_d M B R d.z y x := by
  obtain ⟨yb,yn⟩ := O.pack ok qy hq
  obtain ⟨xb,xn⟩ := O.pack ok px hp
  exact ⟨yb,yn,(O.2.2 y x).mpr ⟨yb,xb,.inr ⟨xn,(refines_iff qy px).mpr le⟩⟩⟩

theorem order : Cond_order_d M B R d.z := by
  constructor
  · intro x xb
    refine (O.2.2 x x).mpr ⟨xb,xb,?_⟩
    by_cases xn : x = d.z
    · exact .inl xn
    obtain ⟨p,k,h⟩ := O.unpack xb xn
    exact .inr ⟨xn,(refines_iff k k).mpr h.refl⟩
  · intro x y v xb yb vb xy yv
    refine (O.2.2 x v).mpr ⟨xb,vb,?_⟩
    by_cases xn : x = d.z
    · exact .inl xn
    obtain ⟨yn,a⟩ := ((O.2.2 x y).mp xy).2.2.resolve_left xn
    obtain ⟨vn,b⟩ := ((O.2.2 y v).mp yv).2.2.resolve_left yn
    obtain ⟨_,kx,_⟩ := O.unpack xb xn
    obtain ⟨_,ky,_⟩ := O.unpack yb yn
    obtain ⟨_,kv,_⟩ := O.unpack vb vn
    exact .inr ⟨vn,(refines_iff kx kv).mpr
      (((refines_iff kx ky).mp a).trans ((refines_iff ky kv).mp b))⟩
  · exact fun x _ xz => ((O.2.2 x d.z).mp xz).2.2.resolve_right fun a => a.1 rfl

end Stage
end Erdos739.Direct
