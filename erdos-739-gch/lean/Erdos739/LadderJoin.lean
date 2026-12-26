module

public import Erdos739.LadderPrefixes

@[expose] public section

/-! # Common graph at a limit of the simultaneous construction

The only row added to the union is at the supremum δ. The shorter
cuts receive a record, while the last cut receives the ladder and its
label γ. All three relations are sets of the ground model. -/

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

structure Join (Z : M.Models ZFC) (F β θ γ δ Y : M.Domain) (A : Q.State M) : Prop where
  len : M.SuccessorOf A.length δ
  graph : M.IsSetRelation (pairs Z) A.graph
  labels : M.IsSetRelation (pairs Z) A.labels
  records : M.IsSetRelation (pairs Z) A.records
  edgeLen : ∀ {x y}, Entry_d M x y A.graph → M.mem y A.length
  labelLen : ∀ {y k}, Entry_d M y k A.labels → M.mem y A.length
  recLen : ∀ {x y}, Entry_d M x y A.records → M.mem y A.length
  le : ∀ {i t A' K V}, At F i t A' K V → A.Extends (pairs Z) A'
  edge : ∀ x, Entry_d M x δ A.graph ↔ β = θ ∧ M.mem x Y
  label : ∀ c, Entry_d M δ c A.labels ↔ β = θ ∧ c = γ
  recd : ∀ x, Entry_d M x δ A.records ↔ M.mem β θ ∧ M.mem x Y

namespace History
variable (h : History Z setup H α B R b τ P π tags J D root γ X one F β)
  (all : Paths Z P setup.θ X) (ok : setup.Valid Z)
  (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
  (dl : M.mem δ setup.L) (cut : ∀ x, M.mem x δ ↔ Reached F β x)
include h

theorem same_rows (a : At F i x A K V) (b' : At F j t A' K₀ V₀)
    (ya : M.mem y A.length) (yb : M.mem y A'.length) :
    (∀ v, Entry_d M v y A.graph ↔ Entry_d M v y A'.graph) ∧
    (∀ v, Entry_d M y v A.labels ↔ Entry_d M y v A'.labels) ∧
    (∀ v, Entry_d M v y A.records ↔ Entry_d M v y A'.records) := by
  rcases h.1.1.compare_eq_l Z.1 (h.index a) (h.index b') with eq | ij | ji
  · subst j
    have same := (a.unique h.1.2.1 b').2.1
    subst A'
    exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  · obtain ⟨e,l,r⟩ := (h.mono ij a b').1.2 y ya
    exact ⟨fun v => (e v).symm,fun v => (l v).symm,fun v => (r v).symm⟩
  exact (h.mono ji b' a).1.2 y yb

include cut

theorem below_cut (a : At F i t A K V) : M.MemberSubset A.length δ :=
  fun x xa => (cut x).mpr ⟨i,h.index a,t,_,_,_,_,K,V,a,xa⟩

omit h in
theorem at_cut (xd : M.mem x δ) : ∃ i t A K V, At F i t A K V ∧ M.mem x A.length := by
  obtain ⟨i,_,t,ρ,G,P₀,D₀,K,V,e,xr⟩ := (cut x).mp xd
  exact ⟨i,t,⟨ρ,G,P₀,D₀⟩,K,V,e,xr⟩

include all ok profiles dl

theorem join (yd : M.MemberSubset Y δ) (gd : M.mem γ δ) :
    ∃ A, Join Z F β setup.θ γ δ Y A := by
  have zf := ZFC.models_zf_l Z
  have irr := KP.mem_irrefl_d (ZF.modelsKP zf) δ
  obtain ⟨σ,len⟩ := KP.exists_successor (ZF.modelsKP zf) δ
  obtainₛ G,eg,edge := ⟪x,y ∈ σ |
    (y ∈ δ ∧ ∃ i t ρ A P D K V, Prior(F,i,t,ρ,A,P,D,K,V) ∧ y ∈ ρ ∧ entry_sat_l(x,y,A)) ∨
    (y = δ ∧ β = setup.θ ∧ x ∈ Y)⟫ using (pairs Z)
  obtainₛ L,el,lab := ⟪y,c ∈ σ |
    (y ∈ δ ∧ ∃ i t ρ A P D K V, Prior(F,i,t,ρ,A,P,D,K,V) ∧ y ∈ ρ ∧ entry_sat_l(y,c,P)) ∨
    (y = δ ∧ β = setup.θ ∧ c = γ)⟫ using (pairs Z)
  obtainₛ R,er,rec' := ⟪x,y ∈ σ |
    (y ∈ δ ∧ ∃ i t ρ A P D K V, Prior(F,i,t,ρ,A,P,D,K,V) ∧ y ∈ ρ ∧ entry_sat_l(x,y,D)) ∨
    (y = δ ∧ β ∈ setup.θ ∧ x ∈ Y)⟫ using (pairs Z)
  have ds : M.MemberSubset δ σ := fun x xd => (len x).mpr (.inl xd)
  have dσ := len.predecessor_mem
  refine ⟨⟨σ,G,L,R⟩,len,eg.1,el.1,er.1,fun e => ((edge _ _).mp e).2.1,
    fun e => ((lab _ _).mp e).1,fun e => ((rec' _ _).mp e).2.1,?_,?_,?_,?_⟩
  · intro j t A K V out
    have ha := (h.legal all ok profiles out).1
    have ad := h.below_cut cut out
    refine ⟨fun x xa => ds x (ad x xa),fun y ya => ?_⟩
    have yδ := ad y ya
    have ys := ds y yδ
    have ne : y ≠ δ := fun eq => irr (eq ▸ yδ)
    have lower : M.MemberSubset y σ := fun x xy =>
      ds x ((ok.params.lambda.1.mem dl).transitive y yδ x xy)
    refine ⟨fun x => ?_,fun c => ?_,fun x => ?_⟩
    · constructor
      · intro xy
        obtain ⟨_,i,v,ρ,G',L',D',K',V',p,yr,e⟩ :=
          ((edge x y).mp xy).2.2.resolve_right (fun e => ne e.1)
        exact ((h.same_rows (A := ⟨ρ,G',L',D'⟩) p out yr ya).1 x).mp e
      · intro e
        exact (edge x y).mpr ⟨lower x (ha.ladders.1 x y e).2.1,ys,
          .inl ⟨yδ,j,t,_,_,_,_,K,V,out,ya,e⟩⟩
    · constructor
      · intro yc
        obtain ⟨_,i,v,ρ,G',L',D',K',V',p,yr,e⟩ :=
          ((lab y c).mp yc).2.2.resolve_right (fun e => ne e.1)
        exact ((h.same_rows (A := ⟨ρ,G',L',D'⟩) p out yr ya).2.1 c).mp e
      · intro e
        exact (lab y c).mpr ⟨ys,lower c (ha.tops.label (ok.params.lambda.1.mem ha.1) e).2,
          .inl ⟨yδ,j,t,_,_,_,_,K,V,out,ya,e⟩⟩
    · constructor
      · intro xy
        obtain ⟨_,i,v,ρ,G',L',D',K',V',p,yr,e⟩ :=
          ((rec' x y).mp xy).2.2.resolve_right (fun e => ne e.1)
        exact ((h.same_rows (A := ⟨ρ,G',L',D'⟩) p out yr ya).2.2 x).mp e
      · intro e
        obtain ⟨_,_,_,_,_,_,row,seq,ran,_⟩ := ha.recs.2 y ⟨x,e⟩
        have xy := (seq.range_isCofinalSubset Z.1 ran).2.1 x ((row x).mpr e)
        exact (rec' x y).mpr ⟨lower x xy,ys,.inl ⟨yδ,j,t,_,_,_,_,K,V,out,ya,e⟩⟩
  · intro x
    exact ⟨fun e => (((edge x δ).mp e).2.2.resolve_left fun a => irr a.1).2,
      fun e => (edge x δ).mpr ⟨ds x (yd x e.2),dσ,.inr ⟨rfl,e⟩⟩⟩
  · intro c
    exact ⟨fun e => (((lab δ c).mp e).2.2.resolve_left fun a => irr a.1).2,
      fun e => (lab δ c).mpr ⟨dσ,ds c (e.2.symm ▸ gd),.inr ⟨rfl,e⟩⟩⟩
  · intro x
    exact ⟨fun e => (((rec' x δ).mp e).2.2.resolve_left fun a => irr a.1).2,
      fun e => (rec' x δ).mpr ⟨ds x (yd x e.2),dσ,.inr ⟨rfl,e⟩⟩⟩

end History

end Erdos739.Direct.Ladder
