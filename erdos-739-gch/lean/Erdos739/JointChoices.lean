module

public import Erdos739.RealizedFormula

@[expose] public section

/-! # Simultaneous choices at the end of §7

Choose the two answers together by internal choice. In particular, a
separate existence proof for every profile at the common vertex y suffices
to obtain the joint functions needed by Lemma 2(ii). -/

namespace Erdos739.Direct
open Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}
variable {Λ ρ W₀ : M.Domain}

theorem PerProfile.choose (rows : Rows (pairs Z) P L θ E)
    (h : PerProfile (pairs Z) B R z b τ T S P L θ slots tags J H root γ y) :
    ∃ G, M.IsSetFunction (pairs Z) G ∧ M.IsDomainOf (pairs Z) L G ∧
      ∀ a t, Entry_d M a t G → Outcome (pairs Z) B R z b τ T S P L θ slots tags J H root γ y a t := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  obtain ⟨X,sq⟩ := ZF.exists_cartesianProduct zf I θ θ
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet zf X
  obtain ⟨W,prod⟩ := ZF.exists_cartesianProduct zf I Y θ
  let env := ((((((((((((((((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push z).push b).push τ).push
    T).push S).push P).push L).push θ).push slots).push tags).push J).push H).push root).push γ).push y
  let φ : BinarySchema 17 :=
    {code := closedₛ (outcome_m kpair_convention_l (.bound 18) (.bound 17) (.bound 16) (.bound 15)
      (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat a t : φ.denote env a t ↔ Outcome I B R z b τ T S P L θ slots tags J H root γ y a t :=
    readₛ outcome_sat_l I Z.1 ..
  have total a (al : M.mem a L) : ∃ t, M.mem t W ∧ φ.denote env a t := by
    obtain ⟨f,af⟩ := (rows.2.1 a).mp al
    obtain ⟨u,k,fn,kt,ok⟩ := h a al f af
    obtain ⟨t,code⟩ := I.total u k
    refine ⟨t,(prod t).mpr ⟨u,(pow u).mpr ?_,k,kt,code⟩,
      (sat a t).mpr ⟨f,u,k,af,code,fn,kt,result_iff.mpr ok⟩⟩
    intro p pu
    obtain ⟨j,c,e⟩ := fn.1.1 p pu
    have jc : Entry_d M j c u := ⟨p,e,pu⟩
    exact (sq p).mpr ⟨j,fn.input_mem_of_pairMember jc,c,fn.output_mem_of_pairMember jc,e⟩
  obtain ⟨G,fn,chosen⟩ := ZFC.uniformize_formula_l I Z φ env total
  exact ⟨G,fn.1,fn.2.1,fun a t at' => (sat a t).mp (chosen a t at')⟩

theorem Classified.alternatives
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (rows : Rows (pairs Z) P setup.L setup.θ setup.E)
    (h : PerProfile (pairs Z) B R setup.z b τ T S P setup.L setup.θ slots tags J D root γ y) :
    Alternatives (pairs Z) B R setup.z b τ T S P setup.L setup.θ J D start := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨G,fn,dom,read⟩ := h.choose rows
  have total a (al : M.mem a setup.L) :
      ∃ t u k, Entry_d M a t G ∧ KPair_d M t u k := by
    obtain ⟨t,e⟩ := (dom a).mp al
    obtain ⟨_,u,k,_,code,_⟩ := read a t e
    exact ⟨t,u,k,e,code⟩
  obtainₛ K,kf,pk := ⟪a ∈ setup.L ↦ k ∈ setup.θ | ∃ t u, entry_sat_l(a,t,G) ∧
    kpair0_sat_l(t,u,k)⟫ using (pairs Z)
  case total =>
    intro a al
    obtain ⟨t,u,k,e,code⟩ := total a al
    exact ⟨k,t,u,e,code⟩
  case unique =>
    rintro a _ k l ⟨t,_,e,code⟩ ⟨v,_,ev,other⟩
    exact (kpair_injective_l M code ((fn.2 a v t ev e) ▸ other)).2
  case bound =>
    rintro a k _ ⟨t,_,e,code⟩
    obtain ⟨_,_,_,_,other,_,kt,_⟩ := read a t e
    exact (kpair_injective_l M other code).2 ▸ kt
  obtainₛ X,_im,U,uf,pu := ⟪a ∈ setup.L ↦ u | ∃ t k, entry_sat_l(a,t,G) ∧
    kpair0_sat_l(t,u,k)⟫ using (pairs Z)
  case total =>
    intro a al
    obtain ⟨t,u,k,e,code⟩ := total a al
    exact ⟨u,t,k,e,code⟩
  case unique =>
    rintro a _ u w ⟨t,_,e,code⟩ ⟨v,_,ev,other⟩
    exact (kpair_injective_l M code ((fn.2 a v t ev e) ▸ other)).1
  refine ⟨root,γ,y,slots,tags,K,U,data.below,data.negative,kf,⟨uf.1,uf.2.1,?_⟩,?_⟩
  · intro a u au
    obtain ⟨_,t,_,e,code⟩ := (pu a u).mp au
    obtain ⟨_,_,_,_,other,hu,_⟩ := read a t e
    exact (kpair_injective_l M other code).1 ▸ hu
  · intro a al f u k af au ak
    obtain ⟨t,e⟩ := (dom a).mp al
    obtain ⟨g,v,j,ag,code,_,_,res⟩ := read a t e
    have ef := rows.1.2 a g f ag af
    have eu := uf.1.2 a v u ((pu a v).mpr ⟨al,t,j,e,code⟩) au
    have ek := kf.1.2 a j k ((pk a j).mpr ⟨al,t,v,e,code⟩) ak
    subst g v j
    exact result_iff.mp res

end Erdos739.Direct
