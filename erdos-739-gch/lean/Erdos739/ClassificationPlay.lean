module

public import Erdos739.ClassificationTrace

@[expose] public section

/-! # The §5 recursion as a first-order relation

The two projections of the history carry the blank-cut invariant
from Lemma 5 and the diagonal club invariant for the labellings. -/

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
variable {B G N Q b₀ z l p p' start bound R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Move / move_m[𝒞] (B R z b τ P L θ N S α J U start K t) in M using I :=
  ⟪∃ i p π γ F G, Formula.satisfies_isDomain_iff(i,K) ∧ Prep.Triple(t,p,π,γ) ∧
    Views(K,F,G) ∧ below_sat_l(B,R,z,p,start) ∧
    (∀ j x, entry_sat_l(j,x,F) → entry_sat_l(p,x,R)) ∧
    (∀ δ, Fusion.CutPoint(F,i,δ) → Fusion.Reserved(p,δ)) ∧
    Labelling(α,θ,π) ∧
    (∀ x y, Before(G,i,x,y) → entry_sat_l(x,y,π)) ∧
    (∀ x y, entry_sat_l(x,y,π) → Before(G,i,x,y) ∨ i ∈ y) ∧
    Decision(B,R,z,b,τ,P,L,θ,N,S,α,J,U,i,p,π,γ)⟫

end

def Play (Z : M.Models ZFC) (setup : Setup M) (B R b τ P S α J U start K β : M.Domain) : Prop :=
  M.IsRecursiveSequence (pairs Z)
    (Move (pairs Z) B R setup.z b τ P setup.L setup.θ setup.N S α J U start) K β

namespace Play
variable (h : Play Z setup B R b τ P S α J U start K β)
include h

theorem trace : Trace Z K β := by
  refine ⟨h.1,fun i ib => ?_⟩
  obtain ⟨t,it⟩ := (h.1.2.2 i).mp ib
  obtain ⟨_,_,_,p,π,γ,_,_,_,code,_⟩ := h.2 i ib t it
  exact ⟨p,π,γ,t,it,code⟩

theorem read (views : Views (pairs Z) K F G) (row : Record K i p π γ) :
    Below_d M B R setup.z p start ∧
    (∃ F', M.IsRestrictionOf (pairs Z) F' F i ∧
      (∀ j x, Entry_d M j x F' → Entry_d M p x R) ∧
      ∀ δ, Fusion.CutPoint F' i δ → Fusion.Reserved p δ) ∧
    Labelling (pairs Z) α setup.θ π ∧
    (∀ x y, Before G i x y → Entry_d M x y π) ∧
    (∀ x y, Entry_d M x y π → Before G i x y ∨ M.mem i y) ∧
    Decision (pairs Z) B R setup.z b τ P setup.L setup.θ setup.N S α J U i p π γ := by
  have ib := row.index h.1
  obtain ⟨t,it,code⟩ := row
  obtain ⟨K',rest,a,p',π',γ',F',G',dom,code',proj,ps,prev,blank,label,keep,late,dec⟩ :=
    h.2 i ib t it
  have eq := dom.eq Z.1 (rest.isDomainOf h.1.2.2 (h.1.1.transitive i ib))
  subst a
  obtain ⟨rfl,rfl,rfl⟩ := code.unique code'
  obtain ⟨rf,rg⟩ := views.restrict proj rest
  exact ⟨ps,⟨F',rf,prev,blank⟩,label,fun x y e => keep x y ((Before.restrict rg).mpr e),
    fun x y e => (late x y e).imp_left (Before.restrict rg).mp,dec⟩

theorem labels (v : Views (pairs Z) K F G) (sg : M.IsSequenceOfLength (pairs Z) G β)
    (sub : M.MemberSubset β setup.θ) : LabelChain Z α setup.θ G β := by
  refine ⟨sg,sub,?_,?_,?_⟩
  · intro i π ip
    obtain ⟨_,_,row⟩ := (v.2.2.2 i π).mp ip
    exact (h.read v row).2.2.1
  · intro i π x y ip
    obtain ⟨_,_,row⟩ := (v.2.2.2 i π).mp ip
    exact (h.read v row).2.2.2.1 x y
  · intro i π x y ip
    obtain ⟨_,_,row⟩ := (v.2.2.2 i π).mp ip
    exact (h.read v row).2.2.2.2.1 x y

theorem fusion (v : Views (pairs Z) K F G) (sf : M.IsSequenceOfLength (pairs Z) F β)
    (sub : M.MemberSubset β setup.θ) :
    ∃ D, Fusion.History Z B R setup.z start D F β := by
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct (ZFC.models_zf_l Z) (pairs Z) setup.θ B
  refine ⟨D,sf,fun i ib p ip => ?_⟩
  obtain ⟨_,_,row⟩ := (v.2.2.1 i p).mp ip
  obtain ⟨ps,⟨F',rest,prev,blank⟩,_⟩ := h.read v row
  obtain ⟨t,code⟩ := (pairs Z).total i p
  exact ⟨F',rest,ps,prev,i,rest.isDomainOf sf.2.2 (sf.1.transitive i ib),
    ⟨t,code,(prod t).mpr ⟨i,sub i ib,p,ps.1,code⟩⟩,blank⟩

end Play

end Erdos739.Direct.Classification
