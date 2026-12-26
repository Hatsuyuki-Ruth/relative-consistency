module

public import Erdos739.Labelling

@[expose] public section

/-! # Unions of the permanent labellings in Lemma 6

At the first appearance of a label y the slot index is below y.
A diagonal intersection therefore avoids every used label. Padding
the family with θ covers shorter histories, including the empty one. -/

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

set_predicate Before / before_m (F β x y) in M :=
  ⟪∃ i ∈ β, ∃ π, entry_sat_l(i,π,F) ∧ entry_sat_l(x,y,π)⟫

section
variable (I : 𝒞.Interpretation M)
set_predicate LabelUnion / labelUnion_m[𝒞] (F β σ) in M using I :=
  ⟪relationSet(σ) ∧ ∀ x y, entry_sat_l(x,y,σ) ↔ Before(F,β,x,y)⟫
end

structure LabelChain (Z : M.Models ZFC) (α θ F β : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) F β
  sub : M.MemberSubset β θ
  legal : ∀ {i π}, Entry_d M i π F → Labelling (pairs Z) α θ π
  keep : ∀ {i π x y}, Entry_d M i π F → Before F i x y → Entry_d M x y π
  late : ∀ {i π x y}, Entry_d M i π F → Entry_d M x y π → Before F i x y ∨ M.mem i y

set_predicate Unused / unused_m (θ F i C) in M :=
  ⟪Oc_club_d(θ,C) ∧ ∀ π, entry_sat_l(i,π,F) → Avoids(π,C)⟫

namespace LabelChain
variable (h : LabelChain Z α θ F β) (params : Prep.Parameters (pairs Z) ω θ L E)
include h

theorem first (seen : Before F β x y) :
    ∃ i π, M.mem i y ∧ Entry_d M i π F ∧ Entry_d M x y π := by
  have zf := ZFC.models_zf_l Z
  obtainₛ A, read := ⟪i ∈ β | ∃ π, entry_sat_l(i,π,F) ∧ entry_sat_l(x,y,π)⟫
  obtain ⟨j,jb,e⟩ := seen
  obtain ⟨i,ia,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf)
    (show ∃ i, M.mem i A from ⟨j,(read j).mpr ⟨jb,e⟩⟩)
  obtain ⟨ib,π,ip,xy⟩ := (read i).mp ia
  refine ⟨i,π,(h.late ip xy).resolve_left ?_,ip,xy⟩
  rintro ⟨k,ki,v⟩
  exact least k ((read k).mpr ⟨h.seq.1.transitive i ib k ki,v⟩) ki

theorem together (a : Before F β x y) (b : Before F β u v) :
    ∃ π, Labelling (pairs Z) α θ π ∧ Entry_d M x y π ∧ Entry_d M u v π := by
  obtain ⟨i,ib,π,ip,xy⟩ := a
  obtain ⟨j,jb,σ,js,uv⟩ := b
  rcases h.seq.1.compare_eq_l Z.1 ib jb with e | ij | ji
  · subst j
    have eq := h.seq.2.1.2 i π σ ip js
    exact ⟨π,h.legal ip,xy,eq.symm ▸ uv⟩
  · exact ⟨σ,h.legal js,h.keep js ⟨i,ij,π,ip,xy⟩,uv⟩
  · exact ⟨π,h.legal ip,xy,h.keep ip ⟨j,ji,σ,js,uv⟩⟩

include params

theorem extends_slot (un : LabelUnion (pairs Z) F β σ) (ip : Entry_d M i π F) :
    AddsAbove π σ i := by
  have ib := (h.seq.2.2 i).mpr ⟨π,ip⟩
  refine ⟨fun x y e => (un.2 x y).mpr ⟨i,ib,π,ip,e⟩,?_⟩
  intro x y e
  obtain ⟨j,τ,jy,jt,xy⟩ := h.first ((un.2 x y).mp e)
  have jb := (h.seq.2.2 j).mpr ⟨τ,jt⟩
  rcases h.seq.1.compare_eq_l Z.1 ib jb with eq | ij | ji
  · exact .inr (eq.symm ▸ jy)
  · exact .inr ((params.theta.1.mem ((h.legal jt).2.1 x y xy).2).transitive j jy i ij)
  · exact .inl (h.keep ip ⟨j,ji,τ,jt,xy⟩)

theorem unused_club : ∃ C, Oc_club_d θ C ∧ ∀ x y, Before F β x y → ¬ M.mem y C := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  obtain ⟨P,pow⟩ := ZF.exists_powerSet zf θ
  let env := (⟨fun _ => θ,fun _ => θ⟩ : Env M 1).push F
  let φ : BinarySchema 2 :=
    {code := closedₛ (unused_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i C : φ.denote env i C ↔ Unused θ F i C := readₛ unused_sat_l Z.1 ..
  have total i (_ : M.mem i θ) : ∃ C, M.mem C P ∧ φ.denote env i C := by
    by_cases active : ∃ π, Entry_d M i π F
    · obtain ⟨π,ip⟩ := active
      obtain ⟨C,club,safe⟩ := (h.legal ip).2.2.2
      exact ⟨C,(pow C).mpr club.1.1,(sat i C).mpr ⟨club,
        fun σ is' => h.seq.2.1.2 i π σ ip is' ▸ safe⟩⟩
    · have full : Oc_club_d θ θ :=
        ⟨⟨fun _ => id,fun _ t _ => t⟩,(params.limit zf).2.2⟩
      exact ⟨θ,(pow θ).mpr full.1.1,(sat i θ).mpr ⟨full,fun π ip => (active ⟨π,ip⟩).elim⟩⟩
  obtain ⟨G,fn,choice⟩ := ZFC.uniformize_formula_l (pairs Z) Z φ env total
  have used i C (e : Entry_d M i C G) := (sat i C).mp (choice i C e)
  obtain ⟨D,club,read⟩ := oc_diagonal_club_l (pairs Z) zf params.omega (params.omega_lt zf)
    params.regular.1 (fn0_of_function_l kp fn) (fun i C e => (used i C e).1)
  refine ⟨D,club,fun x y seen yd => ?_⟩
  obtain ⟨i,π,iy,ip,xy⟩ := h.first seen
  obtain ⟨C,_,ic⟩ := fn.2.2 i (h.sub i ((h.seq.2.2 i).mpr ⟨π,ip⟩))
  exact (used i C ic).2 π ip x y xy (((read y).mp yd).2 i C iy ic)

theorem union : ∃ σ, LabelUnion (pairs Z) F β σ ∧ Labelling (pairs Z) α θ σ := by
  have zf := ZFC.models_zf_l Z
  obtainₛ V, both := ⟪α ∪ θ⟫
  obtainₛ σ, rel, read := ⟪x, y ∈ V | Before(F,β,x,y)⟫ using (pairs Z)
  have bounds x y (seen : Before F β x y) : M.mem x α ∧ M.mem y θ := by
    obtain ⟨_,_,_,ip,xy⟩ := seen
    exact (h.legal ip).2.1 x y xy
  have spec x y : Entry_d M x y σ ↔ Before F β x y :=
    (read x y).trans ⟨fun e => e.2.2,fun e => ⟨(both x).mpr (.inl (bounds x y e).1),
      (both y).mpr (.inr (bounds x y e).2),e⟩⟩
  obtain ⟨C,club,safe⟩ := h.unused_club params
  refine ⟨σ,⟨rel.1,spec⟩,⟨rel.1,?_⟩,fun x y e => bounds x y ((spec x y).mp e),?_,
    C,club,fun x y e => safe x y ((spec x y).mp e)⟩
  · intro x y v xy xv
    obtain ⟨π,label,e,f⟩ := h.together ((spec x y).mp xy) ((spec x v).mp xv)
    exact label.1.2 x y v e f
  · intro x v y xy vy
    obtain ⟨π,label,e,f⟩ := h.together ((spec x y).mp xy) ((spec v y).mp vy)
    exact label.2.2.1 x v y e f

end LabelChain

end Erdos739.Direct.Classification
