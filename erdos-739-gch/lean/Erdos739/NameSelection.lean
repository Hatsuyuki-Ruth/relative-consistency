module

public import Erdos739.NameRecursion

@[expose] public section

/-! # Name selection and coverage for the direct forcing

Prefix independence identifies each order used in the recursion with
the corresponding order in the completed tower. This lets one apply
the uniform schedule to names in that final order. -/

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

/-- The choices of names required at the start of §4. -/
def Listed (Z : M.Models ZFC) (d : Setup M) (Λ H : M.Domain) : Prop :=
  M.IsSequenceOfLength (pairs Z) d.N Λ ∧
    ∀ ξ τ, Entry_d M ξ τ d.N → ∀ C S, AtStage H ξ C S →
      MapName M C S d.z d.L d.θ d.b d.b τ

/-- Bookkeeping asks for a single ground sequence of names, with each
name typed in its earlier order and every final map covered locally. -/
def NameSelection : Prop :=
  ∀ M, ∀ r : Ready M, ∀ ω θ L E Λ z b,
    Prep.Parameters (pairs r.zfc) ω θ L E → M.IsHartogsNumber (pairs r.zfc) Λ L →
    (∀ N, Base r.zfc ⟨ω,θ,L,E,z,b,N⟩) →
    ∃ N, let d : Setup M := ⟨ω,θ,L,E,z,b,N⟩
      ∃ H, Tower r.zfc d Λ H ∧ Listed r.zfc d Λ H ∧
        ∀ B R, AtStage H Λ B R → Covers d H Λ B R

structure Selection (Z : M.Models ZFC) (d : Setup M) (Λ J U N H : M.Domain) : Prop where
  tower : Tower Z (d.names N) Λ H
  seq : M.IsSequenceOfLength (pairs Z) N Λ
  chosen : ∀ {ξ τ B R}, Entry_d M ξ τ N → AtStage H ξ B R →
    Pick (pairs Z) d.L d.θ d.z d.b J U ξ B R τ

theorem Plan.select (plan : Plan Z d Λ J U) (all : ∀ N, Base Z (d.names N))
    (ct : ∃ e : Nat → M.Domain, Function.Surjective e) (ol : M.IsOrdinal Λ) :
    ∃ N H, Selection Z d Λ J U N H := by
  obtain ⟨N,seq,steps⟩ := plan.recurse all ct ol
  obtain ⟨H,tower⟩ := recursive_orders (all N).toValid ol
  refine ⟨N,H,tower,seq,?_⟩
  intro ξ τ B R it slot
  have il := (seq.2.2 ξ).mpr ⟨τ,it⟩
  obtain ⟨g,rest,α,K,C,S,dom,orders,early,choice⟩ := steps ξ il τ it
  have eq := dom.eq Z.1 (rest.isDomainOf seq.2.2 (ol.transitive ξ il))
  subst α
  have prefixTower : Tower Z ((d.names N).names g) ξ K := orders_iff.mp orders
  have agree := tower.agree_through prefixTower (ol.mem il) (.inr il) (.inl rfl)
    (fun i hi t => ⟨fun e => (rest.2 i t).mpr ⟨hi,e⟩,fun e => ((rest.2 i t).mp e).2⟩)
  obtain ⟨_,_,fn⟩ := prefixTower.seq
  obtain ⟨rfl,rfl⟩ := AtStage.unique fn.2.1 ((agree.1 B R).mp slot) early
  exact choice

theorem Selection.listed (sel : Selection Z d Λ J U N H) : Listed Z (d.names N) Λ H :=
  ⟨sel.seq,fun _ _ it _ _ stage => (sel.chosen it stage).1⟩

theorem Selection.covers (sel : Selection Z d Λ J U N H) (plan : Plan Z d Λ J U)
    (base : Base Z (d.names N)) (hart : M.IsHartogsNumber (pairs Z) Λ d.L)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
    (ct : ∃ e : Nat → M.Domain, Function.Surjective e) (slot : AtStage H Λ B R) :
    Covers (d.names N) H Λ B R := by
  intro b p τ bb pb typed t tb tp
  have O := sel.tower.sound slot
  have map := Prep.Certified.restrict O.order (ZFC.models_zf_l Z) typed bb pb tb tp
  obtain ⟨F,mat,answers⟩ := decision_matrix O base map
  obtain ⟨ξ,C,S,il,early,assigned,small⟩ := plan.locate base hart sel.tower gch slot mat
  have P := sel.tower.sound early
  obtain ⟨σ,typeσ,code⟩ := small.typed P base ct
  obtain ⟨u,iu⟩ := (sel.seq.2.2 ξ).mp il
  have eq := (sel.chosen iu early).2 F σ assigned code typeσ
  subst u
  obtain ⟨_,_,_,_,_,_,ns,_⟩ := typeσ
  have ns' := O.name_inclusion P (hart.1.transitive _ il) ns
  exact ⟨ξ,C,S,σ,il,early,iu,ns,code.eq_force O base map ct mat ns' answers⟩

theorem nameSelection : NameSelection := by
  intro V r ω θ L E Λ z b params hart common
  let d : Setup V := ⟨ω,θ,L,E,z,b,z⟩
  have all : ∀ N, Base r.zfc (d.names N) := common
  have ok : d.Valid r.zfc := (common z).toValid
  obtain ⟨J,U,plan⟩ := plan_exists ok hart r.gch
  obtain ⟨N,H,sel⟩ := plan.select all r.countable hart.1
  exact ⟨N,H,sel.tower,sel.listed,fun _ _ slot =>
    sel.covers plan (all N) hart r.gch r.countable slot⟩

end Erdos739.Direct
