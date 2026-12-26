module

public import Erdos739.RequestSlots

@[expose] public section

/-! # Coding an arbitrary partition of the scheduled requests

Keep the slot number as the tag of each positive request. Three
singleton relations store the remaining components after d. This
realizes the nested membership test used by the matching argument. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g h i j k m n s t u v w x y α β δ ξ η : M.Domain}

set_predicate Link / link_m (X a b) in M :=
  ⟪∀ y, y ∈ X ↔ kpair0_sat_l(y,a,b)⟫

set_predicate Path / path_m (t d s w k m) in M :=
  ⟪∃ X Y W, kpair0_sat_l(t,d,X) ∧ Link(X,s,Y) ∧ Link(Y,w,W) ∧ Link(W,k,m)⟫

private theorem link_exists (zf : M.Models ZF) (a b : M.Domain) : ∃ X, Link X a b := by
  obtain ⟨t,code⟩ := (kp_pair_l (ZF.modelsKP zf)).total a b
  obtainₛ X, one := ⟪{t}⟫
  exact ⟨X,fun y => (one y).trans
    ⟨fun eq => eq.symm ▸ code,fun h => kpair_unique_l _ zf.1 h code⟩⟩

private theorem Link.eq (ext : Extensional M) (l : Link X a b) (h : Link Y a b) : X = Y :=
  ext.eq_of_same_members _ _ (fun t => (l t).trans (h t).symm)

private theorem Link.entry (l : Link X a b) (zf : M.Models ZF) : Entry_d M a b X := by
  obtain ⟨t,code⟩ := (kp_pair_l (ZF.modelsKP zf)).total a b
  exact ⟨t,code,(l t).mpr code⟩

private theorem Link.read (l : Link X a b) (e : Entry_d M c d X) : a = c ∧ b = d := by
  obtain ⟨t,code,tx⟩ := e
  exact kpair_injective_l _ ((l t).mp tx) code

private theorem path_exists (zf : M.Models ZF) (d s w k m : M.Domain) :
    ∃ t, Path t d s w k m := by
  obtain ⟨W,kw⟩ := link_exists zf k m
  obtain ⟨Y,wy⟩ := link_exists zf w W
  obtain ⟨X,sx⟩ := link_exists zf s Y
  obtain ⟨t,dx⟩ := (kp_pair_l (ZF.modelsKP zf)).total d X
  exact ⟨t,X,Y,W,dx,sx,wy,kw⟩

private theorem Path.eq (ext : Extensional M) (l : Path t d s w k m)
    (h : Path u d s w k m) : t = u := by
  obtain ⟨X,Y,W,dx,sx,wy,kw⟩ := l
  obtain ⟨A,B,C,da,sa,wb,kc⟩ := h
  have ec := kw.eq ext kc
  subst C
  have eb := wy.eq ext wb
  subst B
  have ea := sx.eq ext sa
  subst A
  exact kpair_unique_l _ ext dx da

/-- The set A can contain unused slots. A tag certifies the precise
tuple scheduled there, and every scheduled positive request has a tag. -/
theorem Timetable.tags (tt : Timetable (pairs Z) P L θ J U) (A : M.Domain) :
    ∃ T, ∀ r : Request M, ∀ m, r.Tagged (pairs Z) T m ↔ AtSlot (pairs Z) J U r m ∧ M.mem m A := by
  have zf := ZFC.models_zf_l Z
  obtainₛ D, spec := ⟪m ∈ A | ∃ d s w k, Allocated(J,U,d,s,w,k,m)⟫ using (pairs Z)
  obtainₛ T, im, f, _fn, _read := ⟪m ∈ D ↦ t | ∃ d s w k, Allocated(J,U,d,s,w,k,m) ∧
    Path(t,d,s,w,k,m)⟫ using (pairs Z)
  case total =>
    intro m md
    obtain ⟨_,d,s,w,k,slot⟩ := (spec m).mp md
    obtain ⟨t,path⟩ := path_exists zf d s w k m
    exact ⟨t,d,s,w,k,slot,path⟩
  case unique =>
    rintro m _ t u ⟨d,s,w,k,h,p⟩ ⟨d',s',w',k',g,q⟩
    have eq := tt.decode (r := ⟨d,s,w,k⟩) (q := ⟨d',s',w',k'⟩) h g
    cases eq
    exact p.eq Z.1 q
  refine ⟨T,fun r m => ⟨?_,?_⟩⟩
  · rintro ⟨X,Y,W,⟨t,dx,ht⟩,sx,wy,kw⟩
    obtain ⟨n,nd,d,s,w,k,slot,X',Y',W',code,l₁,l₂,l₃⟩ := (im t).mp ht
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ dx code
    obtain ⟨rfl,rfl⟩ := l₁.read sx
    obtain ⟨rfl,rfl⟩ := l₂.read wy
    obtain ⟨rfl,rfl⟩ := l₃.read kw
    exact ⟨slot,((spec _).mp nd).1⟩
  · rintro ⟨slot,ma⟩
    have md := (spec m).mpr ⟨ma,r.d,r.s,r.w,r.k,slot⟩
    obtain ⟨t,X,Y,W,dx,sx,wy,kw⟩ := path_exists zf r.d r.s r.w r.k m
    have ht := (im t).mpr ⟨m,md,r.d,r.s,r.w,r.k,slot,X,Y,W,dx,sx,wy,kw⟩
    exact ⟨X,Y,W,⟨t,dx,ht⟩,sx.entry zf,wy.entry zf,kw.entry zf⟩

end Erdos739.Direct.Classification
