module

public import Erdos739.ClassificationWitness

@[expose] public section

/-! # Lemma 6. Finding earlier neighbours

We use the decision form needed in the proof. Part (i) controls every
witness whose entries have been decided below the root. Part (ii)
produces a stronger condition with those decisions and even values on
the old support. Neither part assumes that the proposed colouring is
proper. -/

namespace Erdos739.Direct
open Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g i j k m n s t u v w x y α β δ ξ η : M.Domain}
variable {C D K π σ τ R H : M.Domain}
variable {B G N Q b₀ z l p p' start R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' root tags slots : M.Domain}

/-- The data at the beginning of §6. The tags are the positive requests.
Their slot numbers are distinct and strictly above their split coordinates. -/
structure Classified (Z : M.Models ZFC) (setup : Setup M)
    (B R b τ P S α start root γ π slots tags : M.Domain) : Prop where
  below : Below_d M B R setup.z root start
  label : Labelling (pairs Z) α setup.θ π
  indexed : Indexed Z B setup.z setup.N π slots
  bound : M.mem γ setup.L
  covers : ∃ q : State M, q.Code root ∧ M.mem γ q.graph.length ∧
    ∀ ξ j, Entry_d M ξ j π → M.mem ξ q.support
  index : ∀ {r : Request M} {m}, r.Tagged (pairs Z) tags m → M.mem r.d m ∧ M.mem m setup.θ
  unique : ∀ {r : Request M} {m n}, r.Tagged (pairs Z) tags m → r.Tagged (pairs Z) tags n → m = n
  decode : ∀ {r q : Request M} {m}, r.Tagged (pairs Z) tags m → q.Tagged (pairs Z) tags m → r = q
  negative : NegativeBound (pairs Z) B R setup.z b τ P setup.L setup.θ S slots tags root γ
  positive : ∀ {r : Request M} {m}, r.Tagged (pairs Z) tags m →
    ∀ {v}, Below_d M B R setup.z v root → ∀ {p : State M}, p.Code v →
    ∀ {c}, M.mem c setup.L →
      ∃ u t l, Below_d M B R setup.z u v ∧ Occurs S u t l ∧ M.mem c l ∧
        r.Witness (pairs Z) B R setup.z b τ P setup.L slots t u ∧
        ∀ ξ, M.mem ξ p.support → ∃ k, M.mem k setup.E ∧ ColumnValue u ξ t k

/-- The classification applies at every stage covered by the list of
earlier names, including its endpoint. -/
theorem lemmaSix (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
    {Λ : M.Domain} (names : M.IsSequenceOfLength (pairs Z) setup.N Λ)
    (le : M.MemberSubset α Λ) (graph : GraphTables M B setup.z T S)
    (rows : Rows (pairs Z) P setup.L setup.θ setup.E)
    (sb : M.mem start B) (sn : start ≠ setup.z) (b τ : M.Domain) :
    ∃ root γ π slots tags, Classified Z setup B R b τ P S α start root γ π slots tags := by
  obtain ⟨J,U,tt⟩ := timetable ok.params gch rows
  obtain ⟨v,γ,π,tags,part⟩ := classify O ok graph tt sb sn b τ
  obtain ⟨root,h,cover⟩ := part.cover O ok sb
  obtain ⟨slots,idx⟩ := index_columns O ok names le h.label
  refine ⟨root,γ,π,slots,tags,h.below,h.label,idx,h.bound,cover,h.index,h.unique,h.decode,
    h.negativeBound idx names.2.1,?_⟩
  intro r m tag v vr p pv c cl
  obtain ⟨u,t,l,uv,occ,lt,ev,even⟩ := h.witness O ok rows tag vr pv cl
  exact ⟨u,t,l,uv,occ,lt,(idx.witness_iff names.2.1 uv.1 uv.2.1).mpr ev,even⟩

end Erdos739.Direct
