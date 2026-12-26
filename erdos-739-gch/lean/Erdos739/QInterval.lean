module

public import Erdos739.QRecolour

@[expose] public section

/-! # Correctness of the colouring on an added interval -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L ρ A P D U V x y t b η δ : M.Domain} {p q r : State M}
variable {E α β f g e d c j k : M.Domain}
variable {F : M.Domain}

section
variable (J : 𝒞.Interpretation M)

/-- Only edges with a new endpoint must be proper. A directed edge
has its upper endpoint second. -/
set_predicate ProperNew / properNew_m[𝒞] (A α F) in M using J :=
  ⟪∀ x y, ¬ y ∈ α → pairIn(x,y,A) → ¬ SameValue(F,x,y)⟫

set_predicate Proper / proper_m[𝒞] (A F) in M using J :=
  ⟪∀ x y, pairIn(x,y,A) → ¬ SameValue(F,x,y)⟫

set_predicate Gains / gains_m[𝒞] (ω α F U) in M using J :=
  ⟪∃ n ∈ ω, ∀ x ∈ U, ¬ x ∈ α → ∀ k, pairIn(x,k,F) → k ∈ n⟫

end

namespace Combined
variable (h : Inputs I ω E A α β f g c j e) (mix : Combined I ω A α β f g c j d e F)
include h mix

theorem agrees (sub : M.MemberSubset α β) : M.IsRestrictionOf I f F α := by
  refine ⟨h.old.1.1,fun x k => ⟨fun xk => ?_,fun h => (mix.2 x k h.2).1 h.1⟩⟩
  have xa := h.old.input_mem_of_pairMember xk
  obtain ⟨v,_,xv⟩ := mix.1.2.2 x (sub x xa)
  have eq := h.old.1.2 x v k ((mix.2 x v xv).1 xa) xk
  exact ⟨xa,eq ▸ xv⟩

omit h in
theorem prescribed (db : M.mem d β) (da : ¬ M.mem d α) (free : ¬ Exceptional I A α d) :
    M.PairMember I d e F := by
  obtain ⟨k,_,dk⟩ := mix.1.2.2 d db
  exact ((mix.2 d k dk).2.2 da free).1 rfl ▸ dk

private theorem incompatible (Z : M.Models ZF) (ex : Exceptional I A α x)
    (ny : ¬ M.mem y α) (reg : ¬ Exceptional I A α y)
    (xk : M.PairMember I x k F) (yk : M.PairMember I y k F) : False := by
  obtain ⟨odd,ek,_⟩ := h.safe x k ((mix.2 x k xk).2.1 ex) ex
  obtain ⟨one,other⟩ := (mix.2 y k yk).2.2 ny reg
  by_cases eq : y = d
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) e (one eq ▸ ek)
  obtain ⟨i,_,ik⟩ := other eq
  exact odd (h.code.colours i k ik).1

theorem proper (Z : M.Models ZF) (labels : Labelled I ρ A P) : ProperNew I A α F := by
  rintro x y ny edge ⟨k,xk,yk⟩
  have xy := (labels x y edge).2.1
  have hx := mix.2 x k xk
  have hy := mix.2 y k yk
  by_cases ey : Exceptional I A α y
  · obtain ⟨_,_,old,prev⟩ := h.safe y k (hy.2.1 ey) ey
    by_cases xa : M.mem x α
    · exact old x xa edge (hx.1 xa)
    by_cases ex : Exceptional I A α x
    · exact prev x xy ex edge (hx.2.1 ex)
    · exact mix.incompatible h Z ey xa ex yk xk
  have nx : ¬ M.mem x α := fun xa => ey ⟨ny,x,xa,edge⟩
  by_cases ex : Exceptional I A α x
  · exact mix.incompatible h Z ex ny ey xk yk
  obtain ⟨x₁,x₂⟩ := hx.2.2 nx ex
  obtain ⟨y₁,y₂⟩ := hy.2.2 ny ey
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
  by_cases eq : x = d
  · have ne : y ≠ d := fun he => irr x (he.trans eq.symm ▸ xy)
    obtain ⟨i,_,ik⟩ := y₂ ne
    exact irr e (x₁ eq ▸ (h.code.colours i k ik).2)
  obtain ⟨i,xi,ik⟩ := x₂ eq
  by_cases he : y = d
  · exact irr e (y₁ he ▸ (h.code.colours i k ik).2)
  obtain ⟨l,yl,lk⟩ := y₂ he
  exact h.proper x y nx edge ⟨i,xi,(h.code.inj.2 i l k ik lk).symm ▸ yl⟩

/-- All new colours lie in a bounded initial segment of the relabelling,
apart from at most one exceptional and one prescribed colour. -/
theorem gains (Z : M.Models ZF) (hw : M.IsOmega ω) (fin : FiniteImage I ω c β U)
    (uniq : ∀ x y, M.mem x U → M.mem y U →
      Exceptional I A α x → Exceptional I A α y → x = y) :
    Gains I ω α F U := by
  obtain ⟨n,nw,bd⟩ := fin
  obtain ⟨b,bw,nb⟩ := h.code.inj.1.2.2 n nw
  have lim := hw.isLimitOrdinal (ZF.modelsKP Z)
  obtain ⟨m,mw,bm,em⟩ := larger Z lim bw h.reserved
  have bound : ∃ a, M.mem a ω ∧ M.mem m a ∧
      ∀ x, M.mem x U → Exceptional I A α x → ∀ k, M.PairMember I x k F → M.mem k a := by
    by_cases some : ∃ y, M.mem y U ∧ Exceptional I A α y ∧ M.mem y β
    · obtain ⟨y,yu,ey,yb⟩ := some
      obtain ⟨v,vw,yv⟩ := mix.1.2.2 y yb
      obtain ⟨a,aw,ma,va⟩ := larger Z lim mw vw
      refine ⟨a,aw,ma,fun x xu ex k xk => ?_⟩
      have eq := uniq x y xu yu ex ey
      subst x
      exact mix.1.1.2 y v k yv xk ▸ va
    · obtain ⟨a,aw,ma⟩ := lim.2.2 m mw
      exact ⟨a,aw,ma,fun x xu ex _ xk => (some ⟨x,xu,ex,mix.1.input_mem_of_pairMember xk⟩).elim⟩
  obtain ⟨a,aw,ma,high⟩ := bound
  refine ⟨a,aw,fun x xu nx k xk => ?_⟩
  by_cases ex : Exceptional I A α x
  · exact high x xu ex k xk
  have oa := lim.1.mem aw
  obtain ⟨one,other⟩ := (mix.2 x k xk).2.2 nx ex
  by_cases eq : x = d
  · exact (one eq).symm ▸ oa.transitive m ma e em
  obtain ⟨i,xi,ik⟩ := other eq
  have lt := bd x xu (mix.1.input_mem_of_pairMember xk) i xi
  exact oa.transitive b (oa.transitive m ma b bm) k (h.code.increasing i n k b lt ik nb)

end Combined

end Erdos739.Q
