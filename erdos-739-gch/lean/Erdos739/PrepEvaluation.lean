module

public import Erdos739.PrepNice

@[expose] public section

/-! # Evaluating the ground set of nice names inside the extension -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing

variable {θ B R z U X V : M.Domain} {G : M.Domain → Prop} (r : Run M B R z G)
  (cc : Ccc_d M (pairs r.zfc) θ B R z)
  (pool : ∀ s, M.MemberSubset s B → M.CardinalLessOrEqual (pairs r.zfc) s θ → M.mem s U)
  (space : M.IsFunctionSpace (pairs r.zfc) V X U)

include cc pool space

/-- A new subset of the old X is an evaluation of a single old function
from X to the pool of small condition families. -/
theorem represents {H Y : r.N.Domain}
    (generic : ∀ y, r.N.mem y H ↔ ∃ p, G p ∧ r.j p = y)
    (sub : r.N.MemberSubset Y (r.j X)) :
    ∃ F, M.mem F V ∧ ∀ x, r.N.mem x Y ↔ r.N.mem x (r.j X) ∧
      ∃ D, Entry_d r.N x D (r.j F) ∧ ∃ v, r.N.mem v D ∧ r.N.mem v H := by
  obtain ⟨t,trace⟩ := sm_trace_l (Z := ZFC.models_zf_l r.zfc) r.order r.gen
    r.accepted r.inj r.checks sub
  obtain ⟨F,fn,ok⟩ := nice_name r.order cc pool r.b t X
  refine ⟨F,(space F).mpr fn,fun x => ?_⟩
  constructor
  · intro hx
    have xX := sub x hx
    obtain ⟨i,hi,rfl⟩ := (r.full X x).mp xX
    obtain ⟨D,_,id'⟩ := fn.2.2 i hi
    obtain ⟨v,hv,gv⟩ := ((ok _ _ id').meets r).mp ((trace i).mp hx)
    exact ⟨xX,r.j D,r.entry.mp id',r.j v,r.mem.mpr hv,(generic _).mpr ⟨v,gv,rfl⟩⟩
  · rintro ⟨_,D,hD,v,hv,gh⟩
    obtain ⟨i,d,id',rfl,rfl⟩ := r.pull hD
    obtain ⟨p,gp,rfl⟩ := (generic v).mp gh
    exact (trace i).mpr (((ok _ _ id').meets r).mpr ⟨p,r.mem.mp hv,gp⟩)

theorem nice_power_bound {P : r.N.Domain} (power : r.N.IsPowerSetOf P (r.j X)) :
    r.N.CardinalLessOrEqual (pairs r.extZ) P (r.j V) := by
  have zf := ZFC.models_zf_l r.extZ
  obtain ⟨H,gen,_⟩ := r.gen.value_set_l (ZFC.models_zf_l r.zfc) r.order r.j r.ground
  let W := r.j V
  let A := r.j X
  let I := pairs r.extZ
  obtainₛ f, fn, read := ⟪F ∈ W ↦ Y ∈ P | ∀ x, x ∈ Y ↔
    x ∈ A ∧ ∃ D, entry_sat_l(x,D,F) ∧ ∃ v ∈ D, v ∈ H⟫ using I
  case total =>
    intro F _
    obtainₛ Y, spec := ⟪x ∈ A | ∃ D, entry_sat_l(x,D,F) ∧ ∃ v ∈ D, v ∈ H⟫
    exact ⟨Y,spec⟩
  case unique =>
    exact fun _ _ Y T y t => zf.1.eq_of_same_members Y T (fun x => (y x).trans (t x).symm)
  case bound => exact fun _ Y _ h => (power Y).mpr (fun x hx => ((h x).mp hx).1)
  apply ZFC.surjection_bound_l I r.extZ fn
  intro Y hy
  obtain ⟨F,hF,ev⟩ := represents r cc pool space gen ((power Y).mp hy)
  have fw := r.mem.mpr hF
  exact ⟨r.j F,fw,(read _ _).mpr ⟨fw,ev⟩⟩

end Erdos739.Prep
