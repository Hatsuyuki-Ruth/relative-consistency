module

public import Erdos739.RealizationRecursion

@[expose] public section

/-! # The completed branch through the common vertex -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {T S start slots : M.Domain}

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

/-- For each profile, a single completion works throughout its history.
The graph and the vertex δ are common to all profiles. -/
theorem completion : Completion Z setup H α B R P π γ F δ := by
  intro a _ f af
  obtain ⟨e,p,pre⟩ := run.full_prefix af
  obtain ⟨eb,en⟩ := run.stage.pack run.base.toValid pre.code pre.valid
  obtain ⟨u,hu,answers⟩ := run.complete_answers eb en (run.known pre)
  have atLast := pre.graph.2 δ run.bd.joined.len.predecessor_mem
  have label := (atLast.2.1 γ).mpr ((run.bd.joined.label γ).mpr ⟨rfl,rfl⟩)
  refine ⟨u,e,p,hu,pre.valid,pre.code,label,?_,?_⟩
  · intro ξ j xj
    have xa := (run.label.2.1 ξ j xj).1
    obtain ⟨_,_,g,_,_,_,xg,_,last⟩ := pre.done ξ xa (run.labelled xj)
    exact ⟨fun c jc => ⟨g,xg,last j c xj jc⟩,fun σ k => answers ξ xa j σ k xj⟩
  · intro i it t A' K₀ V out
    have ty := (run.bd.tops t).mpr ⟨i,it,_,_,_,_,K₀,V,out⟩
    refine ⟨(atLast.1 t).mpr ((run.bd.joined.edge t).mpr ⟨rfl,ty⟩),fun T row => ?_⟩
    have keep := run.preserves pre run.oa af (fun _ => id) (fun _ => id) hu answers out row
    exact ⟨pre.graph.trans (run.bd.joined.le out),fun ξ g xg =>
      keep ξ ((run.h.valid out row).idx xg) g xg⟩

end Run

/-- The shorter and final limits work for every history with these data. -/
theorem limits
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (sub : M.MemberSubset α Λ)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (all : Paths Z P setup.θ X) (ow : M.mem one setup.ω) :
    Limits Z setup H α B R b τ P π tags J D root γ X one := by
  refine ⟨limitSteps O base.toValid data.below.1 ow profiles all,?_⟩
  intro F h
  obtain ⟨δ,_,_,_,run⟩ := h.run O base oa sub tower names data profiles all ow
  exact ⟨δ,run.completion⟩

/-- Sections 6–7, including the shorter limits and the final
realization, with no extra hypotheses on the earlier map names. -/
theorem branches
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (sub : M.MemberSubset α Λ)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (graph : GraphTables M B setup.z T S)
    (map : Prep.Certified M B R setup.z b start τ setup.L setup.θ)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (diamond : FunctionalDiamond (pairs Z) D setup.θ) (pair : Pairing (pairs Z) setup.θ J) :
    ∃ y, Branches Z setup B R b τ P π tags J D root γ y := by
  obtain ⟨X,all⟩ := paths profiles.1
  obtain ⟨one,os,ow,odd⟩ := one_exists base.toValid
  obtain ⟨_,δ,_,_,_,run⟩ := run_exists O base oa sub tower names graph map data profiles diamond
    pair all os ow odd
  exact ⟨δ,run.h.branches O base.toValid data.below.1 all run.completion⟩

end Erdos739.Direct.Ladder
