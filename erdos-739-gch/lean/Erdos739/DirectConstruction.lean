module

public import Erdos739.RealizationFinal

@[expose] public section

/-!
# The graph forcing and relative consistency in Theorem 1

Lemma 6 supplies the classification. Sections 6 and 7 give a common
vertex and realize the guesses. Matching the resulting branches forces
a monochromatic edge for every proposed colouring. This part works at
each stage. At the final stage, bookkeeping supplies the columns.
-/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

/-- Sections 5–7 work for arbitrary earlier choices. The lower bound
does not use coverage of the final maps by the name sequence. -/
def LadderConstruction : Prop :=
  ∀ M, ∀ r : Ready M, ∀ d : Setup M, ∀ Λ H,
    Base r.zfc d → M.IsHartogsNumber (pairs r.zfc) Λ d.L →
    Tower r.zfc d Λ H → Listed r.zfc d Λ H →
    ∀ B R T S, AtStage H Λ B R → GraphTables M B d.z T S →
    ∀ Z D J, Profiles (pairs r.zfc) Z d.L d.θ d.E → FunctionalDiamond (pairs r.zfc) D d.θ →
      Pairing (pairs r.zfc) d.θ J →
      BuildAlternatives (pairs r.zfc) B R d.z d.L d.θ T S Z D J

/-- Sections 6–7 through the attachment of the columns at y.
No joint choice, final colour decision or classification is assumed. -/
def CommonLadder : Prop :=
  ∀ M, ∀ r : Ready M, ∀ d : Setup M, ∀ Λ H,
    Base r.zfc d → M.IsHartogsNumber (pairs r.zfc) Λ d.L →
    Tower r.zfc d Λ H → Listed r.zfc d Λ H →
    ∀ B R T S, AtStage H Λ B R → GraphTables M B d.z T S →
    ∀ P D J, Profiles (pairs r.zfc) P d.L d.θ d.E → FunctionalDiamond (pairs r.zfc) D d.θ →
      Pairing (pairs r.zfc) d.θ J →
      ∀ b τ start root γ π slots tags,
        Prep.Certified M B R d.z b start τ d.L d.θ →
        Classified r.zfc d B R b τ P S Λ start root γ π slots tags →
        ∃ y, Branches r.zfc d B R b τ P π tags J D root γ y

/-- The limit construction at the shorter nonzero cuts and the
realization of the columns at the final cut. -/
def LadderLimits : Prop :=
  ∀ M, ∀ r : Ready M, ∀ d : Setup M, ∀ Λ H,
    Base r.zfc d → M.IsHartogsNumber (pairs r.zfc) Λ d.L →
    Tower r.zfc d Λ H → Listed r.zfc d Λ H →
    ∀ B R T S, AtStage H Λ B R → GraphTables M B d.z T S →
    ∀ P D J, Profiles (pairs r.zfc) P d.L d.θ d.E → FunctionalDiamond (pairs r.zfc) D d.θ →
      Pairing (pairs r.zfc) d.θ J →
      ∀ b τ start root γ π slots tags,
        Prep.Certified M B R d.z b start τ d.L d.θ →
        Classified r.zfc d B R b τ P S Λ start root γ π slots tags →
        ∀ X one, Ladder.Paths r.zfc P d.θ X →
          M.SuccessorOf one d.z → M.mem one d.ω → ¬ M.mem one d.E →
          Ladder.Limits r.zfc d H Λ B R b τ P π tags J D root γ X one

theorem ladderLimits : LadderLimits := by
  intro M r d Λ H base hart tower listed B R T S slot _ P D J profiles _ _
  intro b τ start root γ π slots tags _ data X one all _ ow _
  exact Ladder.limits (tower.sound slot) base hart.1 (fun _ => id) tower listed data profiles all ow

theorem commonLadder : CommonLadder := by
  intro M r d Λ H base hart tower listed B R T S slot graph P D J profiles diamond pair
  intro b τ start root γ π slots tags map data
  obtain ⟨X,all⟩ := Ladder.paths profiles.1
  obtain ⟨one,os,ow,odd⟩ := Ladder.one_exists base.toValid
  have bound := ladderLimits M r d Λ H base hart tower listed B R T S slot graph P D J profiles
    diamond pair b τ start root γ π slots tags map data X one all os ow odd
  exact Ladder.branches_of_limits (tower.sound slot) base hart.1 tower listed graph map data
    profiles diamond pair all os ow odd bound

section
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC} {d : Setup M}
  {Λ H α B R T S P D J : M.Domain}
  (O : Stage (pairs Z) d H α B R) (base : Base Z d)
  (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
  (oa : M.IsOrdinal α) (sub : M.MemberSubset α Λ)
  (tower : Tower Z d Λ H) (listed : Listed Z d Λ H)
  (graph : GraphTables M B d.z T S)
  (profiles : Profiles (pairs Z) P d.L d.θ d.E) (diamond : FunctionalDiamond (pairs Z) D d.θ)
include O base gch oa sub tower listed graph profiles diamond

theorem Stage.alternatives (pair : Pairing (pairs Z) d.θ J) :
    BuildAlternatives (pairs Z) B R d.z d.L d.θ T S P D J := by
  intro b p τ bb pb typed start sb sp _
  have map := Prep.Certified.restrict O.order (ZFC.models_zf_l Z) typed bb pb sb sp
  obtain ⟨root,γ,π,slots,tags,data⟩ :=
    lemmaSix O base.toValid gch listed.1 sub graph profiles.1 sb.1 sb.2.1 b τ
  obtain ⟨y,branches⟩ := Ladder.branches O base oa sub tower listed graph map data profiles diamond pair
  exact data.alternatives profiles.1
    (branches.realize O base tower listed oa sub graph data map)

/-- The lower bound does not require the earlier names to cover all maps. -/
theorem Stage.hitDensity : HitDensity M B R d.z d.L d.θ T :=
  hitDensity_of_alternatives (ZFC.models_zf_l Z) O.order base.params.omega base.params.theta
    (fun n hn => ((base.params.even n).mp hn).1) profiles diamond
    (fun _ => O.alternatives base gch oa sub tower listed graph profiles diamond)

end

theorem ladderConstruction : LadderConstruction := by
  intro M r d Λ H base hart tower listed B R T S slot graph P D J profiles diamond pair
  exact (tower.sound slot).alternatives base r.gch hart.1 (fun _ => id) tower listed graph
    profiles diamond pair

theorem build : Forcing.Build := by
  intro V r ω θ L E Z D hw ht hl even profiles diamond
  have params : Prep.Parameters (pairs r.zfc) ω θ L E := ⟨hw,ht,hl,even⟩
  obtain ⟨z,b,N,Λ,H,B,R,T,S,final⟩ := final_order r params
  have O := final.tower.sound final.slot
  obtain ⟨bb,bn,_⟩ := final.base.top O
  exact ⟨B,R,z,b,T,S,O.order,bb,bn,final.graph,final.book,
    fun J pair => ladderConstruction V r ⟨ω,θ,L,E,z,b,N⟩ Λ H final.base final.hart final.tower final.listed
      B R T S final.slot final.tables Z D J profiles diamond pair,
    fun _ _ run => final.cardinals run⟩

theorem theoremOneConsistency : TheoremOneConsistency :=
  Prep.theoremOneConsistency build

theorem relativeConsistency : RelativeConsistency :=
  Prep.relativeConsistency build

/-- Nonderivability of the universal graph statement over ZFC + GCH. -/
theorem not_derives_galvin (con : Consistent ZFC) : ¬ Derives Erdos739.Base Galvin :=
  relativeConsistency_iff_not_derives.mp relativeConsistency con

end Erdos739.Direct
