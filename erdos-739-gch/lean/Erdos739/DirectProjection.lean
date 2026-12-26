module

public import Erdos739.DirectRecursion

@[expose] public section

/-! # Complete projections with the natural inclusions in Lemma 4 -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {C S π : M.Domain}

/-- The graph of the restriction map between the positive conditions. -/
def CutMap (I : 𝒞.Interpretation M) (B C z β π : M.Domain) : Prop :=
  ∀ x y, Entry_d M x y π ↔ M.mem x B ∧ x ≠ z ∧ M.mem y C ∧ y ≠ z ∧ Restricts I β x y

theorem cut_map_exists (Z : M.Models ZFC) (B C z β : M.Domain) :
    ∃ π, CutMap (pairs Z) B C z β π := by
  have zf := ZFC.models_zf_l Z
  obtainₛ U, both := ⟪B ∪ C⟫
  obtainₛ π, _rel, read := ⟪x, y ∈ U | x ∈ B ∧ x ≠ z ∧ y ∈ C ∧ y ≠ z ∧
    Restricts(β,x,y)⟫ using (pairs Z)
  exact ⟨π,fun x y => (read x y).trans ⟨fun h => h.2.2,fun h =>
    ⟨(both x).mpr (.inl h.1),(both y).mpr (.inr h.2.2.1),h⟩⟩⟩

namespace Stage
variable (O : Stage (pairs Z) d H α B R) (P : Stage (pairs Z) d H β C S)
  (ba : M.MemberSubset β α)
include O P ba

theorem inclusion : M.MemberSubset C B := by
  intro x xc
  apply (O.1 x).mpr
  rcases (P.1 x).mp xc with pos | eq
  · obtain ⟨p,px,hp⟩ := (positive_iff (d := d)).mp pos
    exact .inl (positive_iff.mpr ⟨p,px,hp.incl ba⟩)
  · exact .inr eq

theorem order_iff (xc : M.mem x C) (yc : M.mem y C) :
    Entry_d M y x S ↔ Entry_d M y x R := by
  have sub := O.inclusion P ba
  exact (P.2.2 y x).trans (Iff.trans
    ⟨fun h => ⟨sub y yc,sub x xc,h.2.2⟩,fun h => ⟨yc,xc,h.2.2⟩⟩ (O.2.2 y x).symm)

variable (ok : d.Valid Z) (cut : CutMap (pairs Z) B C d.z β π)
include cut

theorem fixes (xc : M.mem x C) (xn : x ≠ d.z) : Entry_d M x x π := by
  obtain ⟨p,px,hp⟩ := P.unpack xc xn
  exact (cut x x).mpr ⟨O.inclusion P ba x xc,xn,xc,xn,(restricts_iff px px).mpr hp.self_cut⟩

omit ba in
theorem functional (xy : Entry_d M x y π) (xv : Entry_d M x v π) : y = v := by
  obtain ⟨xb,xn,yc,yn,ry⟩ := (cut x y).mp xy
  obtain ⟨_,_,vc,vn,rv⟩ := (cut x v).mp xv
  obtain ⟨_,px,_⟩ := O.unpack xb xn
  obtain ⟨q,qy,hq⟩ := P.unpack yc yn
  obtain ⟨r,rv',hr⟩ := P.unpack vc vn
  have eq := ((restricts_iff px qy).mp ry).unique Z.1 ((restricts_iff px rv').mp rv) hq hr
  subst r
  exact qy.eq Z.1 rv'

include ok

/-- A condition is stronger than the inclusion of its own restriction. -/
theorem below_cut (xy : Entry_d M x y π) : Below_d M B R d.z x y := by
  obtain ⟨xb,xn,yc,yn,r⟩ := (cut x y).mp xy
  obtain ⟨_,px,hp⟩ := O.unpack xb xn
  obtain ⟨_,qy,hq⟩ := P.unpack yc yn
  exact O.below ok px hp qy (hq.incl ba) (((restricts_iff px qy).mp r).to_old hp)

/-- Exact lifting at arbitrary stages, including limits. -/
theorem projection (ob : M.IsOrdinal β) : Projection M B R d.z C S d.z π := by
  have zf := ZFC.models_zf_l Z
  refine ⟨O.order,P.order,?_,?_,?_,?_⟩
  · intro x xb xn
    obtain ⟨p,px,hp⟩ := O.unpack xb xn
    obtain ⟨q,hq,rest⟩ := hp.restrict zf ob
    obtain ⟨y,qy⟩ := q.code_exists zf
    obtain ⟨yc,yn⟩ := P.pack ok qy hq
    exact ⟨y,(cut x y).mpr ⟨xb,xn,yc,yn,(restricts_iff px qy).mpr rest⟩⟩
  · intro x y _ _ xy
    obtain ⟨_,_,yc,yn,_⟩ := (cut x y).mp xy
    exact ⟨yc,yn⟩
  · intro x a xb xn xa y c yx yc
    obtain ⟨_,_,ac,an,r₁⟩ := (cut x a).mp xa
    obtain ⟨_,_,cc,cn,r₂⟩ := (cut y c).mp yc
    obtain ⟨_,px,_⟩ := O.unpack xb xn
    obtain ⟨_,qy,_⟩ := O.unpack yx.1 yx.2.1
    obtain ⟨_,ra,hr⟩ := P.unpack ac an
    obtain ⟨_,sc,hs⟩ := P.unpack cc cn
    exact P.below ok sc hs ra hr (((restricts_iff px ra).mp r₁).mono
      ((restricts_iff qy sc).mp r₂) (O.le ok qy px yx.2.2))
  · intro x a xb xn xa c ca
    obtain ⟨_,_,ac,an,r₁⟩ := (cut x a).mp xa
    obtain ⟨p,px,hp⟩ := O.unpack xb xn
    obtain ⟨_,ra,_⟩ := P.unpack ac an
    obtain ⟨s,sc,hs⟩ := P.unpack ca.1 ca.2.1
    obtain ⟨q,hq,le,rest⟩ := hp.lift ok ba ((restricts_iff px ra).mp r₁) hs (P.le ok sc ra ca.2.2)
    obtain ⟨y,qy⟩ := q.code_exists zf
    have yx := O.below ok qy hq px hp le
    exact ⟨y,yx,(cut y c).mpr ⟨yx.1,yx.2.1,ca.1,ca.2.1,(restricts_iff qy sc).mpr rest⟩⟩

omit cut in
theorem projection_exists (ob : M.IsOrdinal β) :
    ∃ π, CutMap (pairs Z) B C d.z β π ∧ Projection M B R d.z C S d.z π := by
  obtain ⟨π,map⟩ := cut_map_exists Z B C d.z β
  exact ⟨π,map,O.projection P ba ok map ob⟩

/-- The projected filter equals the intersection with the smaller poset. -/
theorem projected_iff {G} (gen : Generic_d M B R d.z G) :
    Projected M π C S G a ↔ M.mem a C ∧ G a := by
  constructor
  · rintro ⟨ac,x,gx,y,xy,ya⟩
    have yc := ((cut x y).mp xy).2.2.1
    have sub := O.inclusion P ba
    have gy := gen.upward x y gx (sub y yc) (O.below_cut P ba ok cut xy).2.2
    exact ⟨ac,gen.upward y a gy (sub a ac) ((O.order_iff P ba ac yc).mp ya)⟩
  · rintro ⟨ac,ga⟩
    exact ⟨ac,a,ga,a,O.fixes P ba cut ac (gen.proper a ga).2,P.order.refl a ac⟩

end Stage
end Erdos739.Direct
