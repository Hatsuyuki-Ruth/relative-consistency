module

public import Erdos739.PrepRows

@[expose] public section

/-! # Extending profile heights and diamond guesses independently -/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω θ L E B R z : M.Domain} {p q : State M}
variable {d h A F l D i : M.Domain}

/-- Use a fixed injection of the old support into E at every newly added
coordinate. No support changes during this operation. -/
theorem Rectangle.raiseHeight (Z : M.Models ZF) (rect : Rectangle d A F E)
    (od : M.IsOrdinal d) (dh : M.MemberSubset d h) {f}
    (inj : M.IsSetInjectionFromTo I f A E) :
    ∃ P, Rectangle h A P E ∧ M.MemberSubset F P ∧ Separates d A h P := by
  obtain ⟨U, space⟩ := triple_space Z A h E
  obtainₛ P, spec := ⟪t ∈ U | ∃ x j c, Triple(t,x,j,c) ∧
    (Cell(F,x,j,c) ∨ (¬ j ∈ d ∧ pairIn(x,c,f)))⟫ using I
  obtain ⟨bounds, read⟩ := table_read Z space spec
  have keep x j c (old : Cell F x j c) : Cell P x j c := by
    obtain ⟨hx, hj, hc⟩ := rect.bounds old
    exact (read x j c).mpr ⟨hx, dh j hj, hc, .inl old⟩
  have prev x j c (hj : M.mem j d) (hc : Cell P x j c) : Cell F x j c :=
    ((read x j c).mp hc).2.2.2.resolve_right (fun new => new.1 hj)
  have new x j c (hj : ¬ M.mem j d) (hc : Cell P x j c) : M.PairMember I x c f :=
    (((read x j c).mp hc).2.2.2.resolve_left (fun old => hj (rect.bounds old).2.1)).2
  have sep : Separates d A h P :=
    fun x _ y _ j _ hj c xc yc => inj.2 x y c (new x j c hj xc) (new y j c hj yc)
  refine ⟨P, ⟨bounds, ?_, ?_, ?_⟩, rect.subset Z.1 keep, sep⟩
  · intro x hx j jh
    by_cases jd : M.mem j d
    · obtain ⟨c, xc⟩ := rect.2.1 x hx j jd
      exact ⟨c, keep x j c xc⟩
    · obtain ⟨c, ce, xc⟩ := inj.1.2.2 x hx
      exact ⟨c, (read x j c).mpr ⟨hx, jh, ce, .inr ⟨jd, xc⟩⟩⟩
  · intro x j c k xc xk
    by_cases jd : M.mem j d
    · exact rect.2.2.1 x j c k (prev x j c jd xc) (prev x j k jd xk)
    · exact inj.1.1.2 x c k (new x j c jd xc) (new x j k jd xk)
  · intro x y j c xc yc v vj k xk
    by_cases jd : M.mem j d
    · exact keep y v k (rect.2.2.2 x y j c (prev x j c jd xc) (prev y j c jd yc)
        v vj k (prev x v k (od.transitive j jd v vj) xk))
    · exact (inj.2 x y c (new x j c jd xc) (new y j c jd yc)) ▸ xk

theorem State.raiseHeight (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hp : p.Valid I ω θ L E) (ht : M.mem h θ) (dh : M.MemberSubset p.height h) :
    ∃ q, State.Valid I ω θ L E q ∧ q.Extends p ∧ q.height = h ∧ q.support = p.support := by
  obtain ⟨f, inj⟩ := params.inject_colours Z hp.2.2.1
  obtain ⟨P, rect, sub, sep⟩ := hp.rect.raiseHeight Z (params.theta.1.mem hp.1) dh inj
  exact ⟨{ p with height := h, rows := P }, ⟨ht, hp.2.1, hp.2.2.1, rect, hp.2.2.2.2⟩,
    ⟨dh, fun _ => id, sub, fun _ => id, fun _ => id, sep⟩, rfl, rfl⟩

theorem Guesses.subset (ext : Extensional M) (tri : Guesses l D) {P}
    (keep : ∀ x j c, Cell D x j c → Cell P x j c) : M.MemberSubset D P := by
  refine subset_of_cells ext ?_ keep
  intro t ht
  obtain ⟨x, _, j, _, c, _, h⟩ := tri.1 t ht
  exact ⟨x, j, c, h⟩

/-- Extend the triangular table to h. At the first new index l put the
given function l → l. At all later indices use the identity. -/
theorem Guesses.extend (Z : M.Models ZF) (tri : Guesses l D)
    (oh : M.IsOrdinal h) (lh : M.mem l h) {f} (fn : M.IsSetFunctionFromTo I f l l) :
    ∃ P, Guesses h P ∧ M.MemberSubset D P ∧
      ∀ j c, Cell P l j c ↔ M.PairMember I j c f := by
  obtain ⟨U, space⟩ := triple_space Z h h h
  obtainₛ P, spec := ⟪t ∈ U | ∃ i j c, Triple(t,i,j,c) ∧
    (j ∈ i ∧ c ∈ i ∧ (Cell(D,i,j,c) ∨ (¬ i ∈ l ∧
      ((i = l ∧ pairIn(j,c,f)) ∨ (¬ i = l ∧ c = j)))))⟫ using I
  obtain ⟨_, read⟩ := table_read Z space spec
  have keep x j c (old : Cell D x j c) : Cell P x j c := by
    obtain ⟨xl, jx, cx⟩ := tri.bounds old
    have xh := oh.transitive l lh x xl
    exact (read x j c).mpr ⟨xh, oh.transitive x xh j jx, oh.transitive x xh c cx,
      jx, cx, .inl old⟩
  have atL j c : Cell P l j c ↔ M.PairMember I j c f := by
    have irr := KP.mem_irrefl_d (ZF.modelsKP Z) l
    constructor
    · intro hc
      rcases ((read l j c).mp hc).2.2.2.2.2 with old | ⟨_, h | h⟩
      · exact (irr (tri.bounds old).1).elim
      · exact h.2
      · exact (h.1 rfl).elim
    · intro h
      have jl := fn.input_mem_of_pairMember h
      have cl := fn.output_mem_of_pairMember h
      exact (read l j c).mpr ⟨lh, oh.transitive l lh j jl, oh.transitive l lh c cl,
        jl, cl, .inr ⟨irr, .inl ⟨rfl, h⟩⟩⟩
  refine ⟨P, ⟨?_, ?_, ?_⟩, tri.subset Z.1 keep, atL⟩
  · intro t ht
    obtain ⟨_, x, j, c, code, jx, cx, _⟩ := (spec t).mp ht
    have xh := ((read x j c).mp ⟨t, ht, code⟩).1
    exact ⟨x, xh, j, jx, c, cx, code⟩
  · intro x xh j jx
    by_cases xl : M.mem x l
    · obtain ⟨c, xc⟩ := tri.2.1 x xl j jx
      exact ⟨c, keep x j c xc⟩
    by_cases eq : x = l
    · subst x
      obtain ⟨c, _, h⟩ := fn.2.2 j jx
      exact ⟨c, (atL j c).mpr h⟩
    have jh := oh.transitive x xh j jx
    exact ⟨j, (read x j j).mpr ⟨xh, jh, jh, jx, jx, .inr ⟨xl, .inr ⟨eq, rfl⟩⟩⟩⟩
  · intro x j c k xc xk
    by_cases xl : M.mem x l
    · have old a (h : Cell P x j a) : Cell D x j a :=
        ((read x j a).mp h).2.2.2.2.2.resolve_right (fun z => z.1 xl)
      exact tri.2.2 x j c k (old c xc) (old k xk)
    by_cases eq : x = l
    · subst x
      exact fn.1.2 j c k ((atL j c).mp xc) ((atL j k).mp xk)
    have tail a (h : Cell P x j a) : a = j := by
      have hn := ((read x j a).mp h).2.2.2.2.2.resolve_left (fun v => xl (tri.bounds v).1)
      exact (hn.2.resolve_left (fun v => eq v.1)).2
    exact (tail c xc).trans (tail k xk).symm

theorem State.extend_guesses (Z : M.Models ZF) (params : Parameters I ω θ L E)
    (hp : p.Valid I ω θ L E) (ht : M.mem h θ) (lh : M.mem p.length h)
    {f} (fn : M.IsSetFunctionFromTo I f p.length p.length) :
    ∃ q, State.Valid I ω θ L E q ∧ q.Extends p ∧ q.length = h ∧
      ∀ j c, Cell q.guesses p.length j c ↔ M.PairMember I j c f := by
  have oh := params.theta.1.mem ht
  obtain ⟨P, tri, sub, read⟩ := hp.tri.extend Z oh lh fn
  exact ⟨{ p with length := h, guesses := P }, ⟨hp.1, hp.2.1, hp.2.2.1, hp.rect, ht, tri⟩,
    ⟨fun _ => id, fun _ => id, fun _ => id, oh.transitive _ lh, sub,
      fun _ _ _ _ _ hj hn => (hn hj).elim⟩, rfl, read⟩

end Erdos739.Prep
