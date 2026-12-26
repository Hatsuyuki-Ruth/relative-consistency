module

public import Erdos739.PrepParameters

@[expose] public section

/-! # Extending the support of R and combining conditions at equal height -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}
variable {F P A X d a : M.Domain}

/-- Read a table obtained by Separation, without assuming that external
predicates have sets of realizations. The set and its specification are inputs. -/
theorem table_read (Z : M.Models ZF) {U X Y W : M.Domain}
    (space : ∀ t, M.mem t U ↔ ∃ a, M.mem a X ∧ ∃ j, M.mem j Y ∧ ∃ c, M.mem c W ∧ Triple t a j c)
    {φ : M.Domain → M.Domain → M.Domain → Prop}
    (spec : ∀ t, M.mem t P ↔ M.mem t U ∧ ∃ a j c, Triple t a j c ∧ φ a j c) :
    (∀ t, M.mem t P → ∃ a, M.mem a X ∧ ∃ j, M.mem j Y ∧ ∃ c, M.mem c W ∧ Triple t a j c) ∧
    ∀ a j c, Cell P a j c ↔ M.mem a X ∧ M.mem j Y ∧ M.mem c W ∧ φ a j c := by
  have bounded t (ht : M.mem t P) := (space t).mp ((spec t).mp ht).1
  refine ⟨bounded, fun x i k => ?_⟩
  constructor
  · rintro ⟨t, ht, code⟩
    obtain ⟨_, hx, _, hi, _, hk, c₁⟩ := bounded t ht
    obtain ⟨_, _, _, _, c₂, ok⟩ := (spec t).mp ht
    obtain ⟨rfl, rfl, rfl⟩ := Triple.unique code c₁
    obtain ⟨rfl, rfl, rfl⟩ := Triple.unique code c₂
    exact ⟨hx, hi, hk, ok⟩
  · rintro ⟨hx, hi, hk, ok⟩
    obtain ⟨t, ct⟩ := Triple.exists Z x i k
    exact ⟨t, (spec t).mpr ⟨(space t).mpr ⟨x, hx, i, hi, k, hk, ct⟩, x, i, k, ct, ok⟩, ct⟩

theorem subset_of_cells (ext : Extensional M)
    (coded : ∀ t, M.mem t F → ∃ x j c, Triple t x j c)
    (keep : ∀ x j c, Cell F x j c → Cell P x j c) : M.MemberSubset F P := by
  intro t ht
  obtain ⟨x, j, c, h⟩ := coded t ht
  obtain ⟨u, hu, h'⟩ := keep x j c ⟨t, ht, h⟩
  exact Triple.eq ext h' h ▸ hu

theorem Rectangle.subset (ext : Extensional M) (rect : Rectangle d A F E)
    (keep : ∀ x j c, Cell F x j c → Cell P x j c) : M.MemberSubset F P := by
  refine subset_of_cells ext ?_ keep
  intro t ht
  obtain ⟨x, _, j, _, c, _, h⟩ := rect.1 t ht
  exact ⟨x, j, c, h⟩

/-- Repetitions and changes of row index preserve coherence. This applies
both to support extension and to the union in the chain condition proof. -/
theorem Rectangle.copy (rect : Rectangle d A F E)
    (bounds : ∀ t, M.mem t P → ∃ x, M.mem x X ∧ ∃ j, M.mem j d ∧ ∃ c, M.mem c E ∧ Triple t x j c)
    (rows : ∀ x, M.mem x X → ∃ a, M.mem a A ∧ ∀ j c, Cell P x j c ↔ Cell F a j c) :
    Rectangle d X P E := by
  have atX {x j c} (cell : Cell P x j c) : M.mem x X := by
    obtain ⟨t, ht, code⟩ := cell
    obtain ⟨_, hx, _, _, _, _, code'⟩ := bounds t ht
    exact (Triple.unique code' code).1 ▸ hx
  refine ⟨bounds, ?_, ?_, ?_⟩
  · intro x hx j hj
    obtain ⟨a, ha, read⟩ := rows x hx
    obtain ⟨c, ac⟩ := rect.2.1 a ha j hj
    exact ⟨c, (read j c).mpr ac⟩
  · intro x j c k xc xk
    obtain ⟨a, _, read⟩ := rows x (atX xc)
    exact rect.2.2.1 a j c k ((read j c).mp xc) ((read j k).mp xk)
  · intro x y j c xc yc i ij k xk
    obtain ⟨a, _, read⟩ := rows x (atX xc)
    obtain ⟨b, _, read'⟩ := rows y (atX yc)
    exact (read' i k).mpr (rect.2.2.2 a b j c ((read j c).mp xc)
      ((read' j c).mp yc) i ij k ((read i k).mp xk))

theorem constant_rectangle (Z : M.Models ZF) (X : M.Domain) (od : M.IsOrdinal d)
    {e} (he : M.mem e E) : ∃ P, Rectangle d X P E := by
  obtain ⟨U, space⟩ := triple_space Z X d E
  obtainₛ P, spec := ⟪t ∈ U | ∃ x j c, Triple(t,x,j,c) ∧ c = e⟫
  obtain ⟨bounds, read⟩ := table_read Z space spec
  refine ⟨P, bounds, ?_, ?_, ?_⟩
  · exact fun x hx j hj => ⟨e, (read x j e).mpr ⟨hx, hj, he, rfl⟩⟩
  · intro x j c k xc xk
    exact ((read x j c).mp xc).2.2.2.trans ((read x j k).mp xk).2.2.2.symm
  · intro x y j c _ yc i ij k xk
    obtain ⟨hy, hj, _⟩ := (read y j c).mp yc
    exact (read y i k).mpr ⟨hy, od.transitive j hj i ij, ((read x i k).mp xk).2.2⟩

theorem Rectangle.add (Z : M.Models ZF) (rect : Rectangle d A F E)
    (od : M.IsOrdinal d) (inh : ∃ e, M.mem e E)
    (insert : ∀ x, M.mem x X ↔ M.mem x A ∨ x = a) (fresh : ¬ M.mem a A) :
    ∃ P, Rectangle d X P E ∧ M.MemberSubset F P := by
  by_cases someRow : ∃ b, M.mem b A
  · obtain ⟨b, hb⟩ := someRow
    obtain ⟨U, space⟩ := triple_space Z X d E
    obtainₛ P, spec := ⟪t ∈ U | ∃ x j c, Triple(t,x,j,c) ∧
      (Cell(F,x,j,c) ∨ (x = a ∧ Cell(F,b,j,c)))⟫
    obtain ⟨bounds, read⟩ := table_read Z space spec
    have keep x j c (h : Cell F x j c) : Cell P x j c := by
      obtain ⟨hx, hj, hc⟩ := rect.bounds h
      exact (read x j c).mpr ⟨(insert x).mpr (.inl hx), hj, hc, .inl h⟩
    refine ⟨P, rect.copy bounds ?_, rect.subset Z.1 keep⟩
    intro x hx
    rcases (insert x).mp hx with old | rfl
    · refine ⟨x, old, fun j c => ⟨fun h => ?_, keep x j c⟩⟩
      exact ((read x j c).mp h).2.2.2.resolve_right (fun eq => fresh (eq.1 ▸ old))
    · refine ⟨b, hb, fun j c => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact ((read x j c).mp h).2.2.2.elim (fun h => (fresh (rect.bounds h).1).elim) And.right
      · obtain ⟨_, hj, hc⟩ := rect.bounds h
        exact (read x j c).mpr ⟨hx, hj, hc, .inr ⟨rfl, h⟩⟩
  · obtain ⟨e, he⟩ := inh
    obtain ⟨P, new⟩ := constant_rectangle Z X od he
    exact ⟨P, new, rect.subset Z.1 fun x _ _ h => (someRow ⟨x, (rect.bounds h).1⟩).elim⟩

theorem State.add_index (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hp : p.Valid I ω θ L E) (ha : M.mem a L) :
    ∃ q, State.Valid I ω θ L E q ∧ q.Extends p ∧ M.mem a q.support ∧ q.height = p.height := by
  by_cases old : M.mem a p.support
  · exact ⟨p, hp, .refl p, old, rfl⟩
  let A := p.support
  obtainₛ X, insert := ⟪A ∪ {a}⟫
  obtain ⟨P, rect, sub⟩ := hp.rect.add Z (params.theta.1.mem hp.1) (params.colour_exists Z) insert old
  have inc : M.MemberSubset A X := fun x hx => (insert x).mpr (.inl hx)
  have xl : M.MemberSubset X L := fun x hx =>
    ((insert x).mp hx).elim (hp.2.1 x) (fun e => e.symm ▸ ha)
  have small := ZF.countable_insert_l I Z params.omega hp.2.2.1 insert
  exact ⟨{ p with support := X, rows := P }, ⟨hp.1, xl, small, rect, hp.2.2.2.2⟩,
    ⟨fun _ => id, inc, sub, fun _ => id, fun _ => id, fun _ _ _ _ _ hj hn => (hn hj).elim⟩,
    (insert a).mpr (.inr rfl), rfl⟩

end Erdos739.Prep
