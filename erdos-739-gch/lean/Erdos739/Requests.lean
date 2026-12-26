module

public import Erdos739.Scheduling
public import Erdos739.Density

@[expose] public section

/-!
# Requests and their witnesses (Sections 5–7)

The four components are actual sets of the ground model. A tag for a
positive request is a code below θ used in the diamond schedule. The slots
store the table and name at each label π(ξ), independently of stage order.
-/

namespace Erdos739.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {θ L E Z B R z b τ T S : M.Domain}

structure Request (M : Structure.{u}) where
  d : M.Domain
  s : M.Domain
  w : M.Domain
  k : M.Domain

/-- The profile prefix includes coordinate d. The answer prefix has domain d. -/
def Through (I : 𝒞.Interpretation M) (s f d : M.Domain) : Prop :=
  ∃ δ, M.SuccessorOf δ d ∧ M.IsRestrictionOf I s f δ

def Request.Valid (I : 𝒞.Interpretation M) (Z L θ : M.Domain) (req : Request M) : Prop :=
  M.mem req.d θ ∧ M.mem req.k θ ∧
    (∃ a f, M.mem a L ∧ M.PairMember I a f Z ∧ Through I req.s f req.d) ∧
    M.IsSetFunctionFromTo I req.w req.d θ

/-- This sufficient form of (9) compares answers everywhere below d.
The eventual matched pair agrees on that whole prefix. -/
def Request.Eligible (I : 𝒞.Interpretation M) (f u : M.Domain) (req : Request M) : Prop :=
  FirstSplit I f req.s req.d ∧ AgreeBelow I u req.w req.d

/-- A nested ground table assigns codes to positive requests. -/
def Request.Tagged (I : 𝒞.Interpretation M) (tags code : M.Domain) (req : Request M) : Prop :=
  ∃ X Y W, M.PairMember I req.d X tags ∧ M.PairMember I req.s Y X ∧
    M.PairMember I req.w W Y ∧ M.PairMember I req.k code W

/-- Each permanent slot records its profile coordinate, column table and
the corresponding map name. -/
def Slot (I : 𝒞.Interpretation M) (slots j F σ : M.Domain) : Prop :=
  ∃ t, M.PairMember I j t slots ∧ I.Codes t F σ

/-- The column and map decisions at a vertex. -/
def Entries (I : 𝒞.Interpretation M) (B R z b slots f u y p : M.Domain) : Prop :=
  ∀ j F σ, Slot I slots j F σ →
    (∀ c, M.PairMember I j c f → Occurs F p y c) ∧
    (∀ k, M.PairMember I j k u → Nentry_d B R z b σ y k p)

/-- Equations (5)–(7), witnessed by actual decisions of p. The same profile
must work simultaneously for all slots in (6). -/
def Request.Witness (I : 𝒞.Interpretation M) (B R z b τ Z L slots t p : M.Domain)
    (req : Request M) : Prop :=
  Nentry_d B R z b τ t req.k p ∧
  (∃ a f, M.mem a L ∧ M.PairMember I a f Z ∧ Through I req.s f req.d ∧
    ∀ j F σ, Slot I slots j F σ → ∀ c, M.PairMember I j c f → Occurs F p t c) ∧
  ∀ j F σ, Slot I slots j F σ → M.mem j req.d → ∀ k, M.PairMember I j k req.w →
    Nentry_d B R z b σ t k p

/-- The old labels that can witness a negative request are bounded by γ.
This is the part of Lemma 6(i) used at the last step. -/
def NegativeBound (I : 𝒞.Interpretation M)
    (B R z b τ Z L θ S slots tags root γ : M.Domain) : Prop :=
  ∀ req : Request M, req.Valid I Z L θ →
    (¬ ∃ code, M.mem code θ ∧ req.Tagged I tags code) →
    ∀ p, Below_d M B R z p root → ∀ t label, Occurs S p t label →
      req.Witness I B R z b τ Z L slots t p → M.mem label γ

/-- A completed history gives the decisions at y and preserves the decisions
made at the steps selected for that history. The selected colour can differ
from the final colour. -/
def Realized (I : 𝒞.Interpretation M)
    (B R z b τ T S Z L θ slots tags J H root γ y f u k : M.Domain) : Prop :=
  ∃ p, Below_d M B R z p root ∧ Occurs S p y γ ∧ Nentry_d B R z b τ y k p ∧
    Entries I B R z b slots f u y p ∧
    ∀ req : Request M, req.Valid I Z L θ → req.Eligible I f u →
      ∀ code, M.mem code θ → req.Tagged I tags code →
      ∀ i, M.mem i θ → M.mem req.d i → Scheduled I J H i f u code →
        ∃ t, Occurs T p t y ∧ Nentry_d B R z b τ t req.k p

/-- The common ladder and realized alternatives required from Sections 5–7.
K and U are internal joint assignments, so Lemma 2 applies to them. -/
def Alternatives (I : 𝒞.Interpretation M)
    (B R z b τ T S Z L θ J H start : M.Domain) : Prop :=
  ∃ root γ y slots tags K U, Below_d M B R z root start ∧
    NegativeBound I B R z b τ Z L θ S slots tags root γ ∧
    M.IsSetFunctionFromTo I K L θ ∧ Rows I U L θ θ ∧
    ∀ a, M.mem a L → ∀ f u k, M.PairMember I a f Z → M.PairMember I a u U →
      M.PairMember I a k K → Realized I B R z b τ T S Z L θ slots tags J H root γ y f u k

/-- Form (d, g ↾ (d+1), u ↾ d, k) from a matched pair. This uses
internal restriction twice, with different domains. -/
theorem matched_request (zf : M.Models ZF) (ot : M.IsOrdinal θ)
    {f g a u k d : M.Domain} (al : M.mem a L) (ag : M.PairMember I a g Z)
    (fn : M.IsSetFunctionFromTo I u θ θ) (kt : M.mem k θ)
    (dt : M.mem d θ) (split : FirstSplit I f g d) :
    ∃ req : Request M, req.Valid I Z L θ ∧ req.Eligible I f u ∧
      req.d = d ∧ req.k = k ∧ Through I req.s g d ∧ M.IsRestrictionOf I req.w u d := by
  obtain ⟨δ, succ⟩ := KP.exists_successor (ZF.modelsKP zf) d
  obtain ⟨s, hs⟩ := ZF.exists_restriction zf I g δ
  obtain ⟨w, hw⟩ := ZF.exists_restriction zf I u d
  have ds := succ.predecessor_mem
  have cut j (jd : M.mem j d) : M.mem j δ := (succ j).mpr (.inl jd)
  have agree j (jd : M.mem j δ) : AgreeAt I g s j :=
    fun c => ((hs.2 j c).trans (and_iff_right jd)).symm
  have fs : FirstSplit I f s d := by
    refine ⟨fun j jd c => (split.1 j jd c).trans (agree j (cut j jd) c), fun same => ?_⟩
    exact split.2 (fun c => (same c).trans (agree d ds c).symm)
  have uw : AgreeBelow I u w d := fun j jd c =>
    ((hw.2 j c).trans (and_iff_right jd)).symm
  have pref : Through I s g d := ⟨δ, succ, hs⟩
  exact ⟨⟨d, s, w, k⟩, ⟨dt, kt, ⟨a, g, al, ag, pref⟩,
    hw.isSetFunctionFromTo fn (ot.transitive d dt)⟩, ⟨fs, uw⟩, rfl, rfl, pref, hw⟩

end Erdos739.Forcing
