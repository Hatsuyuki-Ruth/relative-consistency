module

public import Erdos739.QExtension
public import YesMetaZFC.SetTheory.ChoiceMaximal

@[expose] public section

/-!
# Unions of internal chains

Apply the internal maximal subset theorem to the family of chains.
This removes its downward closure requirement from the family of
partial colourings itself.
-/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}

theorem maximal_union (Z : M.Models ZFC) {X : M.Domain}
    (closed : ∀ C F, ZFC.Ch_chain_d X C → M.IsUnionOf F C → M.mem F X) :
    ∃ F, M.mem F X ∧ ∀ G, M.mem G X → M.MemberSubset F G → M.MemberSubset G F := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨P, pow⟩ := ZF.exists_powerSet zf X
  obtainₛ Y, read := ⟪C ∈ P | ZFC.Ch_chain_d(X,C)⟫
  have chains C : M.mem C Y ↔ ZFC.Ch_chain_d X C :=
    (read C).trans ⟨And.right,fun h => ⟨(pow C).mpr h.1,h⟩⟩
  have down A B (by' : M.mem B Y) (ab : M.MemberSubset A B) : M.mem A Y :=
    let hb := (chains B).mp by'
    (chains A).mpr ⟨fun x xa => hb.1 x (ab x xa),
      fun x xa y ya => hb.2 x (ab x xa) y (ab y ya)⟩
  have unions R B (h : ZFC.Ch_chain_d Y R) (un : M.IsUnionOf B R) : M.mem B Y := by
    refine (chains B).mpr ⟨?_,?_⟩
    · intro x xb
      obtain ⟨A,ar,xa⟩ := (un x).mp xb
      exact ((chains A).mp (h.1 A ar)).1 x xa
    · intro x xb y yb
      obtain ⟨A,ar,xa⟩ := (un x).mp xb
      obtain ⟨D,dr,yd⟩ := (un y).mp yb
      rcases h.2 A ar D dr with ad | da
      · exact ((chains D).mp (h.1 D dr)).2 x (ad x xa) y yd
      · exact ((chains A).mp (h.1 A ar)).2 x xa y (da y yd)
  obtain ⟨C,cy,max⟩ := ZFC.ch_max_subset_l (pairs Z) Z down unions
    (X := X) (fun B by' => ((chains B).mp by').1)
  obtainₛ F, un := ⟪⋃ C⟫
  have ch := (chains C).mp cy
  refine ⟨F,closed C F ch un,fun G gx fg => ?_⟩
  have sub a (ac : M.mem a C) : M.MemberSubset a G :=
    fun x xa => fg x ((un x).mpr ⟨a,ac,xa⟩)
  obtainₛ W, ins := ⟪C ∪ {G}⟫
  have wc : M.mem W Y := by
    refine (chains W).mpr ⟨fun a aw =>
      ((ins a).mp aw).elim (ch.1 a) (fun eq => eq.symm ▸ gx),fun a aw b bw => ?_⟩
    rcases (ins a).mp aw with ac | rfl <;> rcases (ins b).mp bw with bc | rfl
    · exact ch.2 a ac b bc
    · exact .inl (sub a ac)
    · exact .inr (sub b bc)
    · exact .inl (fun _ => id)
  have gc := max W wc (fun a ac => (ins a).mpr (.inl ac)) G ((ins G).mpr (.inr rfl))
  exact fun x xg => (un x).mpr ⟨G,gc,xg⟩

theorem up_pair (sub : M.MemberSubset f g) (xc : M.PairMember I x c f) : M.PairMember I x c g := by
  obtain ⟨t,code,tf⟩ := xc
  exact ⟨t,code,sub _ tf⟩

theorem restriction_sub (rest : M.IsRestrictionOf I f g α) : M.MemberSubset f g := by
  intro t tf
  obtain ⟨x,k,code⟩ := rest.1 t tf
  obtain ⟨v,vc,vg⟩ := ((rest.2 x k).mp ⟨t,code,tf⟩).2
  exact I.unique vc code ▸ vg

theorem union_pair {F C} (un : M.IsUnionOf F C) :
    M.PairMember I x c F ↔ ∃ f, M.mem f C ∧ M.PairMember I x c f := by
  constructor
  · rintro ⟨t,code,tf⟩
    obtain ⟨f,fc,h⟩ := (un t).mp tf
    exact ⟨f,fc,t,code,h⟩
  · rintro ⟨f,fc,t,code,tf⟩
    exact ⟨t,code,(un t).mpr ⟨f,fc,tf⟩⟩

/-- Two entries in an internal union occur in a common partial colouring. -/
theorem common_pairs {X C F} (chain : ZFC.Ch_chain_d X C) (un : M.IsUnionOf F C)
    (xc : M.PairMember I x c F) (yk : M.PairMember I y k F) :
    ∃ f, M.mem f C ∧ M.PairMember I x c f ∧ M.PairMember I y k f := by
  obtain ⟨f,fc,xf⟩ := (union_pair un).mp xc
  obtain ⟨g,gc,yg⟩ := (union_pair un).mp yk
  rcases chain.2 f fc g gc with fg | gf
  · exact ⟨g,gc,up_pair fg xf,yg⟩
  · exact ⟨f,fc,xf,up_pair gf yg⟩

end Erdos739.Q
