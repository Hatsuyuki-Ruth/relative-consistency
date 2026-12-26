module

public import Erdos739.DirectRead

@[expose] public section

/-!
# Atomic forcing at a restriction

Induct internally on a name in the earlier order. Below related
conditions, any strengthening on one side can be matched on the other,
and testing an earlier coefficient gives the same answer.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {C S π Λ σ k : M.Domain}
namespace Stage
variable (O : Stage (pairs Z) d H α B R) (P : Stage (pairs Z) d H β C S)
  (ba : M.MemberSubset β α) (ok : d.Valid Z) (cut : CutMap (pairs Z) B C d.z β π)
  (proj : Projection M B R d.z C S d.z π)

include O P ba in
theorem name_inclusion (nt : Name_d M C τ) : Name_d M B τ := by
  obtain ⟨W,tw,closed⟩ := nt
  refine ⟨W,tw,fun t ht v hv => ?_⟩
  obtain ⟨s,c,pair,sw,cc⟩ := closed t ht v hv
  exact ⟨s,c,pair,sw,O.inclusion P ba c cc⟩

include O P ba ok cut proj

theorem coefficient_iff (ua : Entry_d M u a π) (cc : M.mem c C) :
    Entry_d M u c R ↔ Entry_d M a c S := by
  obtain ⟨ub,un,ac,_,_⟩ := (cut u a).mp ua
  have sub := O.inclusion P ba
  constructor
  · intro uc
    have cn : c ≠ d.z := fun eq => un (O.order.zero u ub (eq ▸ uc))
    exact (proj.mono c c (sub c cc) cn (O.fixes P ba cut cc cn) u a ⟨ub,un,uc⟩ ua).2.2
  · intro ac'
    exact O.order.trans u a c ub (sub a ac) (sub c cc) (O.below_cut P ba ok cut ua).2.2
      ((O.order_iff P ba cc ac).mp ac')

private theorem match_iff (rev : Bool) (ns : Name_d M C σ) (nt : Name_d M C τ)
    (ua : Entry_d M u a π)
    (ih : ∀ x i, Entry_d M x i σ → ∀ y j, Entry_d M y j τ →
      ∀ v w, Entry_d M v w π →
      ((if rev then Eq_force_d M B R d.z v y x else Eq_force_d M B R d.z v x y) ↔
       (if rev then Eq_force_d M C S d.z w y x else Eq_force_d M C S d.z w x y))) :
    Eq_match_d M rev B R d.z u σ τ ↔ Eq_match_d M rev C S d.z a σ τ := by
  obtain ⟨ub,un,_⟩ := (cut u a).mp ua
  constructor
  · intro big x i xi w wa wi
    obtain ⟨v,vu,vw⟩ := proj.lift u a ub un ua w wa
    have vi := (O.coefficient_iff P ba ok cut proj vw (name_entry_l M ns xi).2).mpr wi
    obtain ⟨r,y,j,rv,yj,rj,e⟩ := big x i xi v vu vi
    obtain ⟨t,rt⟩ := proj.total r rv.1 rv.2.1
    exact ⟨t,y,j,proj.mono v w vu.1 vu.2.1 vw r t rv rt,yj,
      (O.coefficient_iff P ba ok cut proj rt (name_entry_l M nt yj).2).mp rj,
      (ih x i xi y j yj r t rt).mp e⟩
  · intro small x i xi v vu vi
    obtain ⟨w,vw⟩ := proj.total v vu.1 vu.2.1
    have wi := (O.coefficient_iff P ba ok cut proj vw (name_entry_l M ns xi).2).mp vi
    obtain ⟨t,y,j,tw,yj,tj,e⟩ := small x i xi w (proj.mono u a ub un ua v w vu vw) wi
    obtain ⟨r,rv,rt⟩ := proj.lift v w vu.1 vu.2.1 vw t tw
    exact ⟨r,y,j,rv,yj,(O.coefficient_iff P ba ok cut proj rt (name_entry_l M nt yj).2).mpr tj,
      (ih x i xi y j yj r t rt).mpr e⟩

omit O P ba ok cut proj in
set_predicate Atomic / atomic_m (B R C S z π σ) in M :=
  ⟪name_sat_l(C,σ) → ∀ τ u a, name_sat_l(C,τ) → entry_sat_l(u,a,π) →
    (eq_force_sat_l(B,R,z,u,σ,τ) ↔ eq_force_sat_l(C,S,z,a,σ,τ))⟫

/-- Equality of arbitrary earlier names is decided by exactly the same
conditions after restriction. No external well-foundedness is used. -/
theorem eq_force_iff (ua : Entry_d M u a π) (ns : Name_d M C σ) (nt : Name_d M C τ) :
    Eq_force_d M B R d.z u σ τ ↔ Eq_force_d M C S d.z a σ τ := by
  have zf := ZFC.models_zf_l Z
  let ρ := (((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push C).push S).push d.z).push π
  let φ : UnarySchema 6 := {
    code := closedₛ atomic_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read s : φ.denote ρ s ↔ Atomic B R C S d.z π s := readₛ atomic_sat_l Z.1 ..
  suffices all : ∀ s, φ.denote ρ s from (read σ).mp (all σ) ns τ u a nt ua
  apply entry_ind_l (check_ind_l M zf) φ ρ
  intro s ih
  apply (read s).mpr
  intro hs t p q ht pq
  obtain ⟨pb,_,qc,_⟩ := (cut p q).mp pq
  rw [eq_force_unfold_l M zf (O.name_inclusion P ba hs) (O.name_inclusion P ba ht),
    eq_force_unfold_l M zf hs ht]
  refine and_congr ⟨fun _ => qc,fun _ => pb⟩ (and_congr
    (O.match_iff P ba ok cut proj false hs ht pq ?_)
    (O.match_iff P ba ok cut proj true ht hs pq ?_))
  · intro x i xi y j yj v w vw
    exact (read x).mp (ih x i xi) (name_entry_l M hs xi).1 y v w (name_entry_l M ht yj).1 vw
  · intro y j yj x i xi v w vw
    exact (read x).mp (ih x i xi) (name_entry_l M hs xi).1 y v w (name_entry_l M ht yj).1 vw

/-- In particular, restriction preserves decisions of ground model ordinals. -/
theorem decision_iff (ua : Entry_d M u a π) (ns : Name_d M C σ)
    (bc : M.mem d.b C) (check : Check_d M d.b k τ) :
    Eq_force_d M B R d.z u σ τ ↔ Eq_force_d M C S d.z a σ τ :=
  O.eq_force_iff P ba ok cut proj ua ns (check_name_l M (check_range_l M
    (ZFC.models_zf_l Z)) bc check)

theorem mem_force_iff (ua : Entry_d M u a π) (ns : Name_d M C σ) (nt : Name_d M C τ) :
    Mem_force_d M B R d.z u σ τ ↔ Mem_force_d M C S d.z a σ τ := by
  obtain ⟨ub,un,ac,_⟩ := (cut u a).mp ua
  constructor
  · intro big
    refine ⟨ac,fun w wa => ?_⟩
    obtain ⟨v,vu,vw⟩ := proj.lift u a ub un ua w wa
    obtain ⟨r,y,j,rv,yj,rj,e⟩ := big.2 v vu
    obtain ⟨t,rt⟩ := proj.total r rv.1 rv.2.1
    obtain ⟨ny,jc⟩ := name_entry_l M nt yj
    exact ⟨t,y,j,proj.mono v w vu.1 vu.2.1 vw r t rv rt,yj,
      (O.coefficient_iff P ba ok cut proj rt jc).mp rj,
      (O.eq_force_iff P ba ok cut proj rt ns ny).mp e⟩
  · intro small
    refine ⟨ub,fun v vu => ?_⟩
    obtain ⟨w,vw⟩ := proj.total v vu.1 vu.2.1
    obtain ⟨t,y,j,tw,yj,tj,e⟩ := small.2 w (proj.mono u a ub un ua v w vu vw)
    obtain ⟨r,rv,rt⟩ := proj.lift v w vu.1 vu.2.1 vw t tw
    obtain ⟨ny,jc⟩ := name_entry_l M nt yj
    exact ⟨r,y,j,rv,yj,(O.coefficient_iff P ba ok cut proj rt jc).mpr tj,
      (O.eq_force_iff P ba ok cut proj rt ns ny).mpr e⟩

end Stage
end Erdos739.Direct
