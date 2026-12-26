module

public import Erdos739.LemmaFour

@[expose] public section

/-! # Regular inclusions and maximal antichains in the bookkeeping step -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {Λ A C S π : M.Domain}

namespace Restriction
variable (res : Restriction Z d B R C S β π)
include res

theorem compatible_iff (xc : M.mem x C) (xn : x ≠ d.z) (yc : M.mem y C) (yn : y ≠ d.z) :
    Cmp_d M B R d.z x y ↔ Cmp_d M C S d.z x y := by
  constructor
  · rintro ⟨v,vx,vy⟩
    obtain ⟨a,va⟩ := res.complete.total v vx.1 vx.2.1
    exact ⟨a,res.complete.mono x x (res.subset x xc) xn (res.fixes xc xn) v a vx va,
      (res.complete.mono y y (res.subset y yc) yn (res.fixes yc yn)
        v a ⟨vx.1,vx.2.1,vy⟩ va).2.2⟩
  · rintro ⟨a,ax,ay⟩
    exact ⟨a,⟨res.subset a ax.1,ax.2.1,(res.order xc ax.1).mp ax.2.2⟩,
      (res.order yc ax.1).mp ay⟩

/-- The inclusion on positive conditions is a regular embedding in
the library's sense. Its reduction of u is the actual cut of u. -/
theorem regular_inclusion :
    ∃ F, Reg_embed_d M C S d.z B R d.z F ∧
      ∀ x y, Entry_d M x y F ↔ M.mem x C ∧ x ≠ d.z ∧ x = y := by
  have zf := ZFC.models_zf_l Z
  obtainₛ F, rel, read := ⟪x, y ∈ C | x ≠ d.z ∧ x = y⟫ using (pairs Z)
  have spec x y : Entry_d M x y F ↔ M.mem x C ∧ x ≠ d.z ∧ x = y :=
    (read x y).trans ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.2 ▸ h.1,h.2⟩⟩
  refine ⟨F,⟨rel.1,fun x xc xn => ⟨x,(spec x x).mpr ⟨xc,xn,rfl⟩⟩,?_,?_,?_,?_,?_,?_⟩,spec⟩
  · intro x y xy
    obtain ⟨xc,xn,rfl⟩ := (spec x y).mp xy
    exact ⟨xc,xn,res.subset x xc,xn⟩
  · intro x y v xy xv
    exact ((spec x y).mp xy).2.2.symm.trans ((spec x v).mp xv).2.2
  · intro x y v xv yv
    exact ((spec x v).mp xv).2.2.trans ((spec y v).mp yv).2.2.symm
  · intro x y a c xa yc₂
    obtain ⟨xc,_,rfl⟩ := (spec x a).mp xa
    obtain ⟨yc,_,rfl⟩ := (spec y c).mp yc₂
    exact (res.order yc xc).symm
  · intro x y a c xa yc₂
    obtain ⟨xc,xn,rfl⟩ := (spec x a).mp xa
    obtain ⟨yc,yn,rfl⟩ := (spec y c).mp yc₂
    exact res.compatible_iff xc xn yc yn
  · intro u ub un
    obtain ⟨a,ua⟩ := res.complete.total u ub un
    obtain ⟨ac,an⟩ := res.complete.maps u a ub un ua
    refine ⟨a,ac,an,?_⟩
    intro x y xy xa
    obtain ⟨xc,xn,rfl⟩ := (spec x y).mp xy
    obtain ⟨v,vu,vx⟩ := res.complete.lift u a ub un ua x ⟨xc,xn,xa⟩
    exact ⟨v,vu,(res.weaker vx).2.2⟩

/-- An antichain in the earlier carrier is maximal in one order iff
it is maximal in the other. -/
theorem maximal_iff (sub : M.MemberSubset A C) :
    Max_antichain_d M B R d.z A ↔ Max_antichain_d M C S d.z A := by
  constructor
  · rintro ⟨⟨pos,anti⟩,maximal⟩
    refine ⟨⟨fun x xa => ⟨sub x xa,(pos x xa).2⟩,?_⟩,?_⟩
    · intro x y xa ya same
      exact anti x y xa ya ((res.compatible_iff (sub x xa) (pos x xa).2
        (sub y ya) (pos y ya).2).mpr same)
    · intro x xc xn
      obtain ⟨y,ya,cmp⟩ := maximal x (res.subset x xc) xn
      exact ⟨y,ya,(res.compatible_iff xc xn (sub y ya) (pos y ya).2).mp cmp⟩
  · intro maxA
    obtain ⟨F,reg,spec⟩ := res.regular_inclusion
    obtain ⟨D,read,maxD⟩ := reg_embed_max_l (ZFC.models_zf_l Z) res.complete.big reg maxA
    have eq := Z.1.eq_of_same_members D A fun x => (read x).trans
      ⟨fun ⟨y,ya,yx⟩ => ((spec y x).mp yx).2.2 ▸ ya,
        fun xa => ⟨x,xa,(spec x x).mpr ⟨sub x xa,(maxA.1.1 x xa).2,rfl⟩⟩⟩
    exact eq ▸ maxD

end Restriction
end Erdos739.Direct
