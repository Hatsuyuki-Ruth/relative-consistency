module

public import Erdos739.DirectAtomic

@[expose] public section

/-!
# Entry decisions for earlier names

Forcing a relation entry at old arguments is the same as forcing
membership of the checked ordered pair. The generic criterion removes
any external countability hypothesis from this reduction.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}

set_predicate ReadPair / readPair_m (B R z b τ u x y a v) bound in M :=
  ⟪b ∈ B ∧ below_sat_l(B,R,z,u,b) ∧ kpair_sat_l(a,x,y) ∧ check_sat_l(b,a,v) ∧
    nentry_sat_l(B,R,z,b,τ,x,y,u)⟫

set_predicate ReadEntry / readEntry_m (B R z b τ u x y a v f g) bound in M :=
  ⟪b ∈ B ∧ below_sat_l(B,R,z,u,b) ∧ kpair_sat_l(a,x,y) ∧ check_sat_l(b,a,v) ∧
    check_sat_l(b,x,f) ∧ check_sat_l(b,y,g) ∧ mem_force_sat_l(B,R,z,u,v,τ)⟫

theorem nentry_iff_mem (zf : M.Models ZF) (ord : Cond_order_d M B R z)
    (bb : M.mem b B) (ub : Below_d M B R z u b) (nt : Name_d M B τ)
    (pair : KPair_d M a x y) (ck : Check_d M b a v) :
    Nentry_d B R z b τ x y u ↔ Mem_force_d M B R z u v τ := by
  constructor
  · intro entry
    let ρ : Env M 10 := ⟨fun i => [B,R,z,b,τ,u,x,y,a,v].get i,fun _ => B⟩
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    let e : Fin 2 → Term 10 := Fin.cases (.bound 9) (fun _ => .bound 4)
    have names : ∀ i, Name_d M B ((e i).eval ρ) :=
      Fin.cases (check_name_l M (check_range_l M zf) bb ck) (fun _ => nt)
    have forced := forces_of_generics_l φ (by exact ⟨rfl,rfl⟩)
      readPair_m readPair_m_freeClosed e (.bound 0) (.bound 1) (.bound 2) (.bound 5)
      (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl
      (fun K hK η L _ _ _ h G gen hu ξ val => by
        obtain ⟨hb,le,kp,cv,ne⟩ := (readPair_sat_l hK.1 η).mp h
        have gb := gen.upward _ _ hu hb le.2.2
        obtain ⟨j,checks,full,_⟩ := check_map_l L hK gen gb
        obtain ⟨t,pt,mem⟩ := (nentry_truth_l hK L gen gb (val 1) j checks _ _).mp
          ⟨η.bound 5,hu,ne⟩
        have eq := kpair_unique_l _ (extension_ext_l L hK gen) pt (image_kpair_l j full kp)
        change (extension_l K hK _ _ _ G).mem (ξ.bound 0) (ξ.bound 1)
        rw [← qval_unique_l (checks _ _ cv) (val 0), ← eq]
        exact mem)
      zf ρ ord names ub.1 ub.2.1 ((readPair_sat_l zf.1 ρ).mpr ⟨bb,ub,pair,ck,entry⟩)
    exact (forces_mem_l zf.1 (.bound 0) (.bound 1)
      (⟨fun i => (e i).eval ρ,ρ.free⟩ : Env M 2) u).mp forced
  · intro mem
    obtain ⟨f,cf,nf,_⟩ := zf_check_l M zf bb x
    obtain ⟨g,cg,ng,_⟩ := zf_check_l M zf bb y
    let ρ : Env M 12 := ⟨fun i => [B,R,z,b,τ,u,x,y,a,v,f,g].get i,fun _ => B⟩
    let φ : Formula 1 3 := entry_m (.bound 1) (.bound 0) (.bound 2)
    let e : Fin 3 → Term 12 := Fin.cases (.bound 11) (Fin.cases (.bound 10) (fun _ => .bound 4))
    have names : ∀ i, Name_d M B ((e i).eval ρ) := Fin.cases ng (Fin.cases nf (fun _ => nt))
    have forced := forces_of_generics_l φ (entry_m_freeClosed _ _ _ rfl rfl rfl)
      readEntry_m readEntry_m_freeClosed e (.bound 0) (.bound 1) (.bound 2) (.bound 5)
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
      (fun K hK η L _ _ _ h G gen hu ξ val => by
        obtain ⟨hb,le,kp,cv,cx,cy,m⟩ := (readEntry_sat_l hK.1 η).mp h
        obtain ⟨j,checks,full,_⟩ := check_map_l L hK gen (gen.upward _ _ hu hb le.2.2)
        have mv := (qval_mem_forcing_l L hK gen (checks _ _ cv) (val 2)).mp ⟨η.bound 5,hu,m⟩
        apply (entry_sat_l _ (extension_ext_l L hK gen) ξ (.bound 1) (.bound 0) (.bound 2)).mpr
        change Entry_d _ (ξ.bound 1) (ξ.bound 0) (ξ.bound 2)
        rw [← qval_unique_l (checks _ _ cx) (val 1), ← qval_unique_l (checks _ _ cy) (val 0)]
        exact ⟨_,image_kpair_l j full kp,mv⟩)
      zf ρ ord names ub.1 ub.2.1 ((readEntry_sat_l zf.1 ρ).mpr ⟨bb,ub,pair,ck,cf,cg,mem⟩)
    exact ⟨f,g,cf,cg,(force_entry_l zf.1 ⟨fun i => (e i).eval ρ,ρ.free⟩
      u (.bound 1) (.bound 0) (.bound 2)).mp forced⟩

variable {Z : M.Models ZFC} {C S π Λ σ k : M.Domain}
namespace Stage
variable (O : Stage (pairs Z) d H α B R) (P : Stage (pairs Z) d H β C S)
  (ba : M.MemberSubset β α) (ok : d.Valid Z) (cut : CutMap (pairs Z) B C d.z β π)
  (proj : Projection M B R d.z C S d.z π)
include O P ba ok cut proj

theorem entry_iff (ua : Entry_d M u a π) (nt : Name_d M C τ)
    (bc : M.mem b C) (ab : Entry_d M a b S) :
    Nentry_d B R d.z b τ x y u ↔ Nentry_d C S d.z b τ x y a := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨ub,un,ac,an,_⟩ := (cut u a).mp ua
  obtain ⟨w,pair⟩ := (pairs Z).total x y
  obtain ⟨v,cv,nv,_⟩ := zf_check_l M zf bc w
  have le := (O.coefficient_iff P ba ok cut proj ua bc).mpr ab
  rw [nentry_iff_mem zf O.order (O.inclusion P ba b bc) ⟨ub,un,le⟩ (O.name_inclusion P ba nt) pair cv,
    nentry_iff_mem zf P.order bc ⟨ac,an,ab⟩ nt pair cv]
  exact O.mem_force_iff P ba ok cut proj ua nv nt

end Stage
end Erdos739.Direct
