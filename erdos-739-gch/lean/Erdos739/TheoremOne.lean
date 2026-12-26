module

public import Erdos739.GenericGap

@[expose] public section

/-! # Theorem 1 with preservation across the two forcing extensions

Start with an externally countable model of ZFC + GCH. No transitivity
or external well-foundedness of its membership relation is required.
Both forcings are sets in their respective ground models. -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

variable {M : Structure.{0}}

/-- The graph forcing over the prepared model. The same generic quotient
contains the graph and satisfies all the preservation conclusions. -/
theorem graph_extension (r : Ready M) (prepared : Prepared M) :
    ∃ B R z p, Cond_order_d M B R z ∧ M.mem p B ∧ p ≠ z ∧
      ∀ G, Generic_d M B R z G → ∃ run : Run M B R z G,
        run.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧
        run.N.SatisfiesSentence TheoremOneGraph ∧
        (∀ κ, M.IsCardinal (pairs r.zfc) κ → run.N.IsCardinal (pairs run.extZ) (run.j κ)) ∧
        (∀ κ δ, M.IsCofinality (pairs r.zfc) κ δ →
          run.N.IsCofinality (pairs run.extZ) (run.j κ) (run.j δ)) := by
  obtain ⟨ω,θ,L,E,P,D,hw,ht,hl,even,profiles,diamond⟩ := (prepared_iff r.zfc).mp prepared
  have params : Prep.Parameters (pairs r.zfc) ω θ L E := ⟨hw,ht,hl,even⟩
  obtain ⟨z,b,N,Λ,H,B,R,T,S,final⟩ := final_order r params
  have O := final.tower.sound final.slot
  obtain ⟨bb,bn,_⟩ := final.base.top O
  refine ⟨B,R,z,b,O.order,bb,bn,fun G gen => ?_⟩
  obtain ⟨run⟩ := Forcing.run_exists r.zfc O.order gen
  obtain ⟨gch,cards,cof⟩ :=
    (lemmaFive final.base.toValid final.hart final.tower r.gch final.slot).2.2 G run
  obtain ⟨ow,ot,ol,_,E',_,_,graph,tri,shape,eq,lower,_⟩ := final.gap profiles diamond run
  have chi := (chromatic_eq_iff run.extZ graph (ol.isCardinal (ZFC.models_zf_l run.extZ) _)).mp eq
  exact ⟨run,gch,(satisfies_theoremOne_iff run.extZ).mpr
    ⟨_,_,_,E',ow,ot,ol,graph,tri,shape,chi,lower⟩,cards,cof⟩

/-- Theorem 1. Every first generic admits a second forcing. For every
second generic the composite check map preserves all ground cardinals
and cofinalities. Both orders have a positive condition. -/
theorem theoremOne (r : Ready M) :
    ∃ B R z p, Cond_order_d M B R z ∧ M.mem p B ∧ p ≠ z ∧
      ∀ G, Generic_d M B R z G → ∃ first : Run M B R z G,
        first.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧ Prepared first.N ∧
        ∃ C S w q, Cond_order_d first.N C S w ∧ first.N.mem q C ∧ q ≠ w ∧
          ∀ U, Generic_d first.N C S w U → ∃ last : Run first.N C S w U,
            last.N.SatisfiesSentence (gch_sentence_l kpair_convention_l) ∧
            last.N.SatisfiesSentence TheoremOneGraph ∧ last.N.SatisfiesSentence NotGalvin ∧
            (∀ κ, M.IsCardinal (pairs r.zfc) κ →
              last.N.IsCardinal (pairs last.extZ) (last.j (first.j κ))) ∧
            (∀ κ δ, M.IsCofinality (pairs r.zfc) κ δ →
              last.N.IsCofinality (pairs last.extZ) (last.j (first.j κ)) (last.j (first.j δ))) := by
  obtain ⟨_,_,_,_,B,R,z,p,_,_,order,pb,pn,_,_,_,prepare⟩ := Prep.lemmaTwo r.zfc r.gch
  refine ⟨B,R,z,p,order,pb,pn,fun G gen => ?_⟩
  obtain ⟨first,gch,prepared,cards,cof⟩ := prepare G gen
  obtain ⟨e,onto⟩ := r.countable
  have ready : Ready first.N :=
    ⟨first.extZ,gch,extension_countable_l (ZFC.models_zf_l r.zfc) e onto⟩
  obtain ⟨C,S,w,q,order',qc,qn,build⟩ := graph_extension ready prepared
  refine ⟨first,gch,prepared,C,S,w,q,order',qc,qn,fun U generic => ?_⟩
  obtain ⟨last,gch',graph,cards',cof'⟩ := build U generic
  exact ⟨last,gch',graph,gap_refutes_galvin last.extZ (gap_of_theoremOne last.extZ graph),
    fun κ hk => cards' _ (cards κ hk),fun κ δ h => cof' _ _ (cof κ δ h)⟩

/-- Realize the two generics and exhibit a countable countermodel with
the stronger graph conclusion as well as the negation of Galvin. -/
theorem countermodel (con : Consistent ZFC) :
    ∃ N : Structure.{0}, N.Models CounterTheory ∧ N.SatisfiesSentence TheoremOneGraph ∧
      ∃ e : Nat → N.Domain, Function.Surjective e := by
  obtain ⟨V,r⟩ := initial con
  obtain ⟨B,R,z,_,order,pb,pn,prepare⟩ := theoremOne r
  obtain ⟨e,onto⟩ := r.countable
  obtain ⟨G,gen,_⟩ := internal_generic_l order e onto pb pn
  obtain ⟨first,_,_,_,_,_,_,order',qc,qn,build⟩ := prepare G gen
  obtain ⟨e',onto'⟩ := extension_countable_l (B := B) (R := R) (z := z) (G := G)
    (ZFC.models_zf_l first.zfc) e onto
  obtain ⟨U,gen',_⟩ := internal_generic_l order' e' onto' qc qn
  obtain ⟨last,gch,graph,neg,_⟩ := build U gen'
  refine ⟨last.N,⟨last.extZ.1,?_⟩,graph,extension_countable_l (ZFC.models_zf_l first.extZ) e' onto'⟩
  intro t ht
  rcases ht with (ht | rfl) | rfl
  · exact last.extZ.2 t ht
  · exact gch
  · exact neg

end Erdos739.Direct
