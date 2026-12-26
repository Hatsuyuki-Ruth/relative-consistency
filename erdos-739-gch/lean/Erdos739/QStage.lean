module

public import Erdos739.QGraph

@[expose] public section

/-! # What the graph coordinate alone gives in the generic extension -/

namespace Erdos739.Q
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing

variable {Z : M.Models ZFC} {ω θ L E B R z C V w π T S : M.Domain}
  (params : Prep.Parameters (pairs Z) ω θ L E)

/-- In each tail there is a top with its entire earlier neighbourhood
strictly inside that tail. -/
def HighLadders {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (L A : M.Domain) : Prop :=
  ∀ γ, M.mem γ L → ∃ y, M.mem y L ∧ (∃ x, M.PairMember I x y A) ∧
    ∀ x, M.PairMember I x y A → M.mem γ x

include params

theorem Presentation.generic {G : M.Domain → Prop} (r : Run M B R z G)
    (O : Presentation (pairs Z) ω θ L C V w) (proj : Projection M B R z C V w π)
    (tables : Tables M B z π T S) :
    ∃ A F, r.Reads T A ∧ HighLadders (pairs r.extZ) (r.j L) A ∧
      Symmetrizes (pairs r.extZ) A F ∧ Graph (pairs r.extZ) (r.j L) F ∧
      TriangleFree (pairs r.extZ) F ∧ LadderShape (pairs r.extZ) (r.j L) F (r.j θ) := by
  have zf := ZFC.models_zf_l Z
  have ze := ZFC.models_zf_l r.extZ
  have o := params.lambda.1
  have ol := image_ordinal_l (N := r.N) r.j r.inj r.full zf.1
    (internal_foundation_l r.order zf r.gen) o
  have graph := O.graph_order proj o tables
  obtain ⟨A, _, read, data⟩ := r.graph_union o graph
  obtain ⟨F, gf, sym⟩ := Labelled.symmetrize ze ol data.1
  refine ⟨A, F, read, ?_, sym, gf, data.triangleFree ze ol sym, data.shape ze ol sym⟩
  intro γ gl
  obtain ⟨u, ul, rfl⟩ := (r.full L γ).mp gl
  obtainₛ D, spec := ⟪v ∈ B | High(S,u,v)⟫
  have dense : Dense_d M B R z (fun v => M.mem v D) r.b := by
    intro t tb
    obtain ⟨v, vt, high⟩ := O.high proj params tables ul r.b t tb
    exact ⟨v, vt, (spec v).mpr ⟨vt.1,high⟩⟩
  obtain ⟨v, gv, vd⟩ := r.gen.meets r.b r.accepted D dense
  obtain ⟨vb,vn⟩ := r.gen.proper v gv
  obtain ⟨_,y,b,ub,yb⟩ := (spec v).mp vd
  obtain ⟨c,vc⟩ := proj.total v vb vn
  obtain ⟨cc,cn⟩ := proj.maps v c vb vn vc
  obtain ⟨p,pc,h⟩ := O.unpack cc cn
  obtain ⟨edges,labs⟩ := tables v vb vn c vc p pc
  have lab := (labs y b).mp yb
  have yr := (h.tops.label (o.mem h.1) lab).1
  have yl := o.transitive _ h.1 y yr
  obtain ⟨a,ay⟩ := h.tops.2.2.2.1 y b lab
  refine ⟨r.j y, r.mem.mpr yl, ⟨r.j a, (r.reads_at read a y).mpr
    ⟨v,gv,(edges a y).mpr ay⟩⟩, fun t edge => ?_⟩
  obtain ⟨x, _, rfl⟩ := (r.full y t).mp (data.1 t _ edge).2.1
  have old : Entry_d M x y p.graph := by
    apply (r.fixed gv read graph.edges _).mp edge
    intro s sv
    obtain ⟨d,sd⟩ := proj.total s sv.1 sv.2.1
    have dc := proj.mono v c vb vn vc s d sv sd
    obtain ⟨q,qd,_⟩ := O.unpack dc.1 dc.2.1
    exact ((tables s sv.1 sv.2.1 d sd q qd).1 x y).trans
      (((O.le qd pc dc.2.2).2 y yr).1 x)
  obtain ⟨_,xy,k,kx,yk⟩ := h.ladders.1 x y old
  have eq := h.tops.2.2.1.2 y b k lab yk
  exact r.mem.mpr (((o.mem yl).mem xy).transitive k kx u (eq ▸ ub))

/-- Q itself, with both reading tables and the extra zero used by the
forcing library. No column or preservation hypothesis is needed here. -/
theorem graph_forcing (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    ∃ B R z x T S, Presentation (pairs Z) ω θ L B R z ∧ Cond_order_d M B R z ∧
      M.mem x B ∧ x ≠ z ∧ M.Equinumerous (pairs Z) B L ∧
      GraphOrder Z B R z L θ T S ∧
      (∀ γ, M.mem γ L → ∀ p, Dense_d M B R z (High S γ) p) ∧
      ∀ G, ∀ r : Run M B R z G,
        ∃ A F, r.Reads T A ∧ HighLadders (pairs r.extZ) (r.j L) A ∧
          Symmetrizes (pairs r.extZ) A F ∧ Graph (pairs r.extZ) (r.j L) F ∧
          TriangleFree (pairs r.extZ) F ∧ LadderShape (pairs r.extZ) (r.j L) F (r.j θ) := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨B, R, z, O⟩ := order_exists zf (pairs Z) ω θ params.lambda.1
  obtain ⟨π, proj⟩ := identity zf O.order
  obtain ⟨T,S,tables⟩ := O.tables proj params.lambda.1
  obtain ⟨a,al⟩ := (length_limit params).2.1
  obtain ⟨ρ,s⟩ := KP.exists_successor (ZF.modelsKP zf) a
  obtain ⟨p,h,_⟩ := blank (pairs Z) ω θ zf (succ_lt zf (length_limit params) al s) s
  obtain ⟨x,pc⟩ := p.code_exists zf
  obtain ⟨xb,xn⟩ := O.pack pc h
  exact ⟨B,R,z,x,T,S,O,O.order,xb,xn,O.size params gch,O.graph_order proj params.lambda.1 tables,
    fun _ gl => O.high proj params tables gl, fun _ r => O.generic params r proj tables⟩

end Erdos739.Q
