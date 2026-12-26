module

public import Erdos739.LadderShortLimit

@[expose] public section

/-! # The last ladder and the hypotheses for realizing guesses in stage order -/

namespace Erdos739.Direct.Ladder
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing Erdos739.Direct.Classification

universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {setup : Setup M} {A : Q.State M}
  {Λ H α B R b τ P π tags J D root γ X one F δ Y K : M.Domain}
  {ξ j k c T S e σ start slots : M.Domain}

/-- A full simultaneous construction with the graph of (10). In
particular, every labelled column is present at *each* chosen top. -/
structure Run (Z : M.Models ZFC) (setup : Setup M)
    (Λ H α B R b τ P π tags J D root γ X one F δ Y : M.Domain)
    (A : Q.State M) (K : M.Domain) : Prop where
  base : Base Z setup
  oa : M.IsOrdinal α
  sub : M.MemberSubset α Λ
  tower : Tower Z setup Λ H
  names : Listed Z setup Λ H
  stage : Stage (pairs Z) setup H α B R
  profiles : Profiles (pairs Z) P setup.L setup.θ setup.E
  all : Paths Z P setup.θ X
  ow : M.mem one setup.ω
  label : Labelling (pairs Z) α setup.θ π
  h : History Z setup H α B R b τ P π tags J D root γ X one F setup.θ
  bd : Boundary Z setup α F setup.θ γ δ Y A K
  present : ∀ {i t A' K₀ V ξ j}, At F i t A' K₀ V → Entry_d M ξ j π → M.mem ξ K₀

/-- Every completed history has all labelled columns, including
at the very first chosen top. -/
theorem History.run
    (h : History Z setup H α B R b τ P π tags J D root γ X one F setup.θ)
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (sub : M.MemberSubset α Λ)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (all : Paths Z P setup.θ X) (ow : M.mem one setup.ω) :
    ∃ δ Y A K, Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K := by
  have ok := base.toValid
  obtain ⟨δ,Y,A,K,bd⟩ := h.boundary all ok profiles (ok.params.limit (ZFC.models_zf_l Z)) (.inl rfl)
  refine ⟨δ,Y,A,K,base,oa,sub,tower,names,O,profiles,all,ow,data.label,h,bd,?_⟩
  intro i t A' K₀ V ξ j out lab
  obtain ⟨_,_,layer⟩ := h.layer_at out
  obtain ⟨_,_,_,row⟩ := layer.some_row all ok profiles
  obtain ⟨w,cw,wr⟩ := layer.below row
  obtain ⟨p,pr,_,covers⟩ := data.covers
  obtain ⟨q,qr,hq⟩ := O.unpack data.below.1 data.below.2.1
  have same := qr.unique pr
  subst q
  exact (O.le ok cw pr wr.2.2).support hq (layer.legal row) ξ (covers ξ j lab)

theorem run_exists
    (O : Stage (pairs Z) setup H α B R) (base : Base Z setup) (oa : M.IsOrdinal α)
    (sub : M.MemberSubset α Λ)
    (tower : Tower Z setup Λ H) (names : Listed Z setup Λ H)
    (graph : GraphTables M B setup.z T S)
    (map : Prep.Certified M B R setup.z b start τ setup.L setup.θ)
    (data : Classified Z setup B R b τ P S α start root γ π slots tags)
    (profiles : Profiles (pairs Z) P setup.L setup.θ setup.E)
    (diamond : FunctionalDiamond (pairs Z) D setup.θ) (pair : Pairing (pairs Z) setup.θ J)
    (all : Paths Z P setup.θ X)
    (os : M.SuccessorOf one setup.z) (ow : M.mem one setup.ω) (odd : ¬ M.mem one setup.E) :
    ∃ F δ Y A K, Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K := by
  have ok := base.toValid
  obtain ⟨F,h⟩ := history O base oa tower names graph map data profiles diamond pair all os ow odd
    (limitSteps O ok data.below.1 ow profiles all)
  exact ⟨F,h.run O base oa sub tower names data profiles all ow⟩

namespace Run
variable (run : Run Z setup Λ H α B R b τ P π tags J D root γ X one F δ Y A K)
include run

theorem labelled (e : Entry_d M ξ j π) : M.mem ξ K := by
  obtain ⟨_,_,_,_,out⟩ := run.h.at_index run.base.toValid.zero_lt_theta
  exact (run.bd.support ξ).mpr ⟨_,_,_,_,_,out,run.present out e⟩

theorem name (xa : M.mem ξ α) (xs : Entry_d M ξ σ setup.N) : Name_d M B σ :=
  run.names.name run.tower run.stage run.oa run.sub xa xs

theorem order_at (xa : M.mem ξ α) :
    ∃ C S, AtStage H ξ C S ∧ Stage (pairs Z) setup H ξ C S :=
  run.tower.has _ (.inr (run.sub _ xa))

theorem name_at (xa : M.mem ξ α) : ∃ σ, Entry_d M ξ σ setup.N :=
  (run.names.1.2.2 ξ).mp (run.sub _ xa)

theorem same_stage {C C' S S'} (a : AtStage H ξ C S) (b' : AtStage H ξ C' S') :
    C = C' ∧ S = S' := by
  obtain ⟨_,_,seq⟩ := run.tower.seq
  exact AtStage.unique seq.2.1 a b'

theorem same_value (xa : M.mem ξ α) (xs : Entry_d M ξ σ setup.N)
    (eb : M.mem e B) (en : e ≠ setup.z)
    (left : Nentry_d B R setup.z setup.b σ δ c e)
    (right : Nentry_d B R setup.z setup.b σ δ k e) : c = k := by
  obtain ⟨C,S,slot,O⟩ := run.order_at xa
  obtain ⟨π',cut⟩ := run.stage.restriction O run.base (run.oa.mem xa) (run.oa.transitive _ xa)
  obtain ⟨v,ev⟩ := cut.complete.total e eb en
  obtain ⟨_,_,vc,vn,_⟩ := (cut.cut _ _).mp ev
  obtain ⟨db,dn,top⟩ := run.base.top O
  have cert : Prep.Certified M C S setup.z setup.b setup.b σ setup.L setup.θ :=
    ⟨db,below_refl_l O.order db dn,run.names.2 ξ σ xs C S slot⟩
  exact cert.unique O.order (ZFC.models_zf_l Z) ⟨vc,vn,top _ vc⟩
    (entry_iff_value.mp ((cut.entry ev cert.name).mp left))
    (entry_iff_value.mp ((cut.entry ev cert.name).mp right))

end Run

end Erdos739.Direct.Ladder
