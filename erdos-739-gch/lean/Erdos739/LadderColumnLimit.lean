module

public import Erdos739.LadderColumns

@[expose] public section

/-! # The union column, its omission property and dependence

At either kind of limit the union below the last vertex is a ground
function. Its value is independent of answers at later forcing stages. -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
  {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {setup : Setup M} {p q s h₀ : State M} {A A' : Q.State M}
  {α β γ ξ ζ η ρ ω θ L E B R H τ b T S P J D N K G F W X Y U V : M.Domain}
  {i j k a c f g u v l x y t e m n w d z π σ δ one old new : M.Domain}
  {root start tags slots Λ : M.Domain} {r r' : Request M}
variable {C₀ C₁ F₀ V₀ K₀ R₀ B₀ T₀ U₀ f₀ u₀ a₀ b₀ δ₀ flag : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Column / column_m[𝒞] (F f u ξ G) in M using I :=
  ⟪relationSet(G) ∧ ∀ x c, entry_sat_l(x,c,G) ↔ Cell(F,f,u,ξ,x,c)⟫

end

theorem Column.unique (a : Column (pairs Z) F f u ξ G)
    (b : Column (pairs Z) F f u ξ Y) : G = Y :=
  relation_eq Z.1 a.1 b.1 (fun x c => (a.2 x c).trans (b.2 x c).symm)

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
include h

theorem column (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (out : At F j t A K V) (xk : M.mem ξ K)
    (cut : ∀ x, M.mem x δ ↔ Reached F β x) :
    ∃ G, Column (pairs Z) F f u ξ G ∧ M.IsSetFunctionFromTo (pairs Z) G δ setup.ω := by
  have zf := ZFC.models_zf_l Z
  have bounds {x c} (e : Cell F f u ξ x c) : M.mem x δ ∧ M.mem c setup.ω := by
    obtain ⟨i,y,A',K₀,V₀,T,g,atI,row,xg,xc⟩ := cell_iff.mp e
    have fn := ((h.valid atI row).family.2.2 ξ g xg).1
    exact ⟨(cut x).mpr ⟨i,h.index atI,y,_,_,_,_,K₀,V₀,atI,fn.input_mem_of_pairMember xc⟩,
      fn.output_mem_of_pairMember xc⟩
  obtainₛ G,fn,read := ⟪x ∈ δ ↦ c ∈ setup.ω | Cell(F,f,u,ξ,x,c)⟫ using (pairs Z)
  case total => exact fun x xd => h.cell_total all af hu out xk ((cut x).mp xd)
  case unique => exact fun _ _ _ _ => h.cell_unique
  exact ⟨G,⟨fn.1.1,fun x c => (read x c).trans ⟨And.right,fun e => ⟨(bounds e).1,e⟩⟩⟩,fn⟩

theorem cell_of_visible
    (same : CopyAt (pairs Z) π β ξ f u g v) (all : Paths Z P setup.θ X)
    (ag : Entry_d M a g P) (hv : M.IsSetFunctionFromTo (pairs Z) v setup.θ setup.θ)
    (old : Cell F f u ξ x c) : Cell F g v ξ x c := by
  obtain ⟨i,y,A',K₀,V₀,T,w,atI,row,xw,xc⟩ := cell_iff.mp old
  obtain ⟨j,succ,lay⟩ := h.layer_at atI
  have ib := h.index atI
  have sub : M.MemberSubset j β := by
    intro n nj
    rcases (succ n).mp nj with ni | eq
    · exact h.1.1.transitive i ib n ni
    · exact (Z.1.eq_of_same_members n i eq).symm ▸ ib
  have visible : CopyAt (pairs Z) π j ξ f u g v :=
    ⟨fun n nj => same.1 n (sub n nj),fun ζ l le e lj => same.2 ζ l le e (sub l lj)⟩
  obtain ⟨U,new⟩ := lay.row all ag hv
  exact cell_iff.mpr ⟨i,y,_,_,_,U,w,atI,new,(lay.dep row new visible w).mp xw,xc⟩

theorem independent (all : Paths Z P setup.θ X)
    (af : Entry_d M a f P) (ag : Entry_d M a₀ g P)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (hv : M.IsSetFunctionFromTo (pairs Z) v setup.θ setup.θ)
    (same : CopyAt (pairs Z) π β ξ f u g v)
    (left : Column (pairs Z) F f u ξ G) (right : Column (pairs Z) F g v ξ Y) : G = Y := by
  have rev : CopyAt (pairs Z) π β ξ g v f u :=
    ⟨fun i ib c => (same.1 i ib c).symm,fun ζ j le e jb c => (same.2 ζ j le e jb c).symm⟩
  apply relation_eq Z.1 left.1 right.1
  intro x c
  exact (left.2 x c).trans (Iff.trans
    ⟨h.cell_of_visible same all ag hv,h.cell_of_visible rev all af hu⟩ (right.2 x c).symm)

end History

namespace Column
variable (col : Column (pairs Z) F f u ξ G)
include col

theorem keep (out : At F j t A K V) (row : RowAt V f u T) (xg : Entry_d M ξ g T)
    (xc : Entry_d M x c g) : Entry_d M x c G :=
  (col.2 x c).mpr (cell_iff.mpr ⟨j,t,_,_,_,T,g,out,row,xg,xc⟩)

variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
include h

theorem fn : M.IsSetFunction (pairs Z) G :=
  ⟨col.1,fun x c k xc xk => h.cell_unique ((col.2 x c).mp xc) ((col.2 x k).mp xk)⟩

theorem restriction (out : At F j t A K V) (row : RowAt V f u T) (xg : Entry_d M ξ g T) :
    M.IsRestrictionOf (pairs Z) g G A.length := by
  have old := ((h.valid out row).family.2.2 ξ g xg).1
  refine ⟨old.1.1,fun x c => ⟨fun xc =>
    ⟨old.input_mem_of_pairMember xc,col.keep out row xg xc⟩,?_⟩⟩
  rintro ⟨xa,xc⟩
  obtain ⟨k,_,xk⟩ := old.2.2 x xa
  exact (col.fn h).2 x k c (col.keep out row xg xk) xc ▸ xk

theorem omits (ok : setup.Valid Z) (ow : M.mem one setup.ω)
    (all : Paths Z P setup.θ X) (af : Entry_d M a f P)
    (hu : M.IsSetFunctionFromTo (pairs Z) u setup.θ setup.θ)
    (out : At F j t A K V) (xk : M.mem ξ K)
    (tops : ∀ x, M.mem x Y → PreviousTop F β x) (ρ : M.Domain) :
    Q.Omits (pairs Z) setup.ω setup.E G ρ Y :=
  h.omits ok ow all af hu out xk (col.fn h)
    (fun _ _ _ _ _ rec' _ _ row xg _ _ xc => col.keep rec' row xg xc) tops ρ

end Column

end Erdos739.Direct.Ladder
