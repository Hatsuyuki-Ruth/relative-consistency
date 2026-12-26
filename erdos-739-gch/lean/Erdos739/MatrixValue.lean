module

public import Erdos739.MatrixName

@[expose] public section

/-! # Interpreting an antichain name

In a generic extension each row contributes a unique answer. This
determines the domain and range bound and accounts for every pair in
the interpreted name. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {Z : M.Models ZFC}
  {α β γ δ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
  {F i j k ρ σ η A P D U V Y L θ ω E Λ C S t p q : M.Domain}

variable {G : M.Domain → Prop}

theorem check_at (r : Run M B R z G) (gb : G b) (a t) (ct : Check_d M b a t) :
    Qval_d M B R z G t (r.j a) := by
  have zf := ZFC.models_zf_l r.zfc
  obtain ⟨v,hv⟩ := name_value_l (R := R) (z := z) (U := G)
    (check_name_l M (check_range_l M zf) (r.gen.proper b gb).1 ct)
  have eq := (gval_check_map_l r.order zf r.gen r.accepted r.j r.checks a v).mp
    ⟨b,t,gb,ct,hv⟩
  exact eq.symm ▸ hv

namespace MatrixName
variable (name : MatrixName (pairs Z) d.b F τ) (r : Run M B R d.z G)
  (gb : G d.b) {w : r.N.Domain} (val : Qval_d M B R d.z G τ w)
include name gb val

theorem mem (a : r.N.Domain) : r.N.mem a w ↔
    ∃ i f p k, Entry_d M i f F ∧ G p ∧ Entry_d M p k f ∧ KPair_d r.N a (r.j i) (r.j k) := by
  have zf := ZFC.models_zf_l r.zfc
  refine (qval_mem_l r.order zf r.gen val).trans ⟨?_,?_⟩
  · rintro ⟨s,p,e,gp,hv⟩
    obtain ⟨i,f,k,u,hf,pk,pair,ck⟩ := (name.2 s p).mp e
    have eq := qval_unique_l (check_at r gb u s ck) hv
    exact ⟨i,f,p,k,hf,gp,pk,eq ▸ image_kpair_l (N := r.N) r.j r.full pair⟩
  · rintro ⟨i,f,p,k,hf,gp,pk,code⟩
    obtain ⟨u,pair⟩ := (pairs Z).total i k
    obtain ⟨s,ck,_,_⟩ := zf_check_l M zf (r.gen.proper _ gb).1 u
    have eq := kpair_unique_l _ r.extZ.1 (image_kpair_l (N := r.N) r.j r.full pair) code
    exact ⟨s,p,(name.2 s p).mpr ⟨i,f,k,u,hf,pk,pair,ck⟩,gp,eq ▸ check_at r gb u s ck⟩

theorem entry (a c : r.N.Domain) : Entry_d r.N a c w ↔
    ∃ i f p k, Entry_d M i f F ∧ G p ∧ Entry_d M p k f ∧ r.j i = a ∧ r.j k = c := by
  constructor
  · rintro ⟨u,code,hu⟩
    obtain ⟨i,f,p,k,hf,gp,pk,pair⟩ := (name.mem r gb val u).mp hu
    exact ⟨i,f,p,k,hf,gp,pk,kpair_injective_l _ pair code⟩
  · rintro ⟨i,f,p,k,hf,gp,pk,rfl,rfl⟩
    obtain ⟨u,code⟩ := (pairs r.extZ).total (r.j i) (r.j k)
    exact ⟨u,code,(name.mem r gb val u).mpr ⟨i,f,p,k,hf,gp,pk,code⟩⟩

theorem function (mat : Matrix Z d B R F) :
    r.N.IsSetFunctionFromTo (pairs r.extZ) w (r.j d.L) (r.j d.θ) := by
  have total a (ha : r.N.mem a (r.j d.L)) :
      ∃ c, r.N.mem c (r.j d.θ) ∧ Entry_d r.N a c w := by
    obtain ⟨i,il,rfl⟩ := (r.full _ a).mp ha
    obtain ⟨f,hf⟩ := (mat.1.2.2 i).mp il
    obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
    obtain ⟨p,pa,gp⟩ := meets_maximal r maxA
    obtain ⟨k,kt,pk⟩ := fn.2.2 p pa
    exact ⟨r.j k,r.mem.mpr kt,(name.entry r gb val _ _).mpr ⟨i,f,p,k,hf,gp,pk,rfl,rfl⟩⟩
  refine ⟨⟨?_,?_⟩,fun a => ⟨?_,?_⟩,total⟩
  · intro a ha
    obtain ⟨i,_,_,k,_,_,_,pair⟩ := (name.mem r gb val a).mp ha
    exact ⟨r.j i,r.j k,pair⟩
  · intro a c v ac av
    obtain ⟨i,f,p,k,hf,gp,pk,hi,hk⟩ := (name.entry r gb val a c).mp ac
    obtain ⟨j,g,q,l,hg,gq,ql,hj,hl⟩ := (name.entry r gb val a v).mp av
    have ij := r.inj (hi.trans hj.symm)
    subst j
    have fg := mat.1.2.1.2 i f g hf hg
    subst g
    obtain ⟨A,maxA,fn⟩ := mat.2 i f hf
    obtain ⟨s,_,sp,sq⟩ := r.common gp gq
    have pq := maxA.1.2 p q (fn.input_mem_of_pairMember pk) (fn.input_mem_of_pairMember ql)
      ⟨s,sp,sq.2.2⟩
    subst q
    exact hk.symm.trans ((congrArg r.j (fn.1.2 p k l pk ql)).trans hl)
  · intro ha
    obtain ⟨c,_,ac⟩ := total a ha
    exact ⟨c,ac⟩
  · rintro ⟨c,ac⟩
    obtain ⟨i,f,_,_,hf,_,_,hi,_⟩ := (name.entry r gb val a c).mp ac
    exact (r.full d.L a).mpr ⟨i,(mat.1.2.2 i).mpr ⟨f,hf⟩,hi⟩

end MatrixName

/-- The top condition forces the exact map type, with the same check base
for every stage. -/
theorem Matrix.typed (mat : Matrix Z d B R F) (O : Stage (pairs Z) d H α B R)
    (base : Base Z d) (ct : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ τ, MapName M B R d.z d.L d.θ d.b d.b τ ∧ MatrixName (pairs Z) d.b F τ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨bb,bn,_⟩ := base.top O
  obtain ⟨τ,nt,name⟩ := mat.code bb
  obtain ⟨s,cs,ns,_⟩ := zf_check_l M zf bb d.L
  obtain ⟨t,cth,nth,_⟩ := zf_check_l M zf bb d.θ
  refine ⟨τ,⟨s,t,cs,cth,ns,nth,nt,?_⟩,name⟩
  let ρ := fn_env_l s t τ
  have names := fn_env_names_l ns nth nt
  apply of_generics O.order ct (forces_regular_l O.order zf fn_body_m ρ names) bb bn
  intro G gen gb
  obtain ⟨r⟩ := run_exists Z O.order gen
  let η : Env r.N 3 := qenv_l zf ρ names
  have hv : Env_val_d zf ρ η := qenv_val_l zf ρ names
  apply (forcing_truth_l O.order zf gen fn_body_m fn_body_closed_l ρ η hv).mpr
  apply (fn_body_formula_l (pairs r.extZ) r.extZ.1 η).mpr
  have vs : Qval_d M B R d.z G s (η.bound 1) := hv (.bound 1)
  have vt : Qval_d M B R d.z G t (η.bound 2) := hv (.bound 2)
  have val : Qval_d M B R d.z G τ (η.bound 0) := hv (.bound 0)
  change r.N.IsSetFunctionFromTo (pairs r.extZ) (η.bound 0) (η.bound 1) (η.bound 2)
  rw [qval_unique_l vs (check_at r gb _ _ cs),qval_unique_l vt (check_at r gb _ _ cth)]
  exact name.function r gb val mat

/-- A default row takes the value zero at every member of one maximal
antichain. This produces a typed name even at unused slots or before a matrix is valid. -/
theorem default_map (O : Stage (pairs Z) d H α B R) (base : Base Z d)
    (ct : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ τ, MapName M B R d.z d.L d.θ d.b d.b τ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨bb,bn,top⟩ := base.top O
  obtain ⟨A,maxA⟩ := top_antichain_l O.order (KP.exists_pair (ZF.modelsKP zf))
    bb bn (fun p pb _ => top p pb)
  have zt := base.toValid.zero_lt_theta
  obtainₛ f, fn, _read := ⟪p ∈ A ↦ k ∈ d.θ | k = d.z⟫ using (pairs Z)
  obtainₛ Y, _im, F, seq, read := ⟪i ∈ d.L ↦ g | g = f⟫ using (pairs Z)
  have mat : Matrix Z d B R F := by
    refine ⟨⟨base.params.lambda.1,seq.1,seq.2.1⟩,fun i g ig => ⟨A,maxA,?_⟩⟩
    exact ((read i g).mp ig).2.symm ▸ fn
  obtain ⟨τ,typed,_⟩ := mat.typed O base ct
  exact ⟨τ,typed⟩

end Erdos739.Direct
