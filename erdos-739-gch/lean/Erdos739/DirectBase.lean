module

public import Erdos739.DirectEntry

@[expose] public section

/-! # A common check base and the zeroth stage of the direct construction -/

namespace Erdos739.Direct
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {d : Setup M} {p q r s : State M}
  {α β γ ξ H K J T W B R z b N x y a c u v f g τ : M.Domain}
variable {Z : M.Models ZFC} {ω θ L E C S w π : M.Domain}

theorem Setup.Valid.zero_mem (ok : d.Valid Z) : M.mem d.z d.ω := by
  obtain ⟨e,empty,ew⟩ := ok.params.omega.1.1
  exact Z.1.eq_of_same_members e d.z (fun a => iff_of_false (empty a) (ok.zero a)) ▸ ew

theorem Setup.Valid.zero_lt_theta (ok : d.Valid Z) : M.mem d.z d.θ :=
  ok.params.theta.1.transitive _ (ok.params.omega_lt (ZFC.models_zf_l Z)) _ ok.zero_mem

/-- No possible assignment at vertex zero carries an edge, a label or a record. -/
theorem first_row {t : Q.State M} (zf : M.Models ZF) (empty : ∀ a, ¬ M.mem a z)
    (ht : t.Valid I ω θ L) :
    (∀ x, ¬ M.PairMember I x z t.graph) ∧ (∀ b, ¬ M.PairMember I z b t.labels) ∧
      (∀ x, ¬ M.PairMember I x z t.records) := by
  have no x (e : M.PairMember I x z t.graph) := empty x (ht.ladders.1 x z e).2.1
  refine ⟨no,fun b lab => ?_,fun x recd => ?_⟩
  · obtain ⟨x,e⟩ := ht.tops.2.2.2.1 z b lab
    exact no x e
  · obtain ⟨_,_,_,_,U,f,read,seq,ran,_⟩ := ht.recs.2 z ⟨x,recd⟩
    exact empty x ((seq.range_isCofinalSubset zf.1 ran).2.1 x ((read x).mpr recd))

private theorem weakest_graph (params : Prep.Parameters (pairs Z) ω θ L E)
    (empty : ∀ a, ¬ M.mem a z) (zl : M.mem z L) :
    ∃ t : Q.State M, t.Valid (pairs Z) ω θ L ∧
      ∀ s : Q.State M, s.Valid (pairs Z) ω θ L → s.Extends (pairs Z) t := by
  have zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  obtain ⟨one,succ⟩ := KP.exists_successor kp z
  obtain ⟨t,ht,len⟩ := Q.blank (pairs Z) ω θ zf
    (Q.succ_lt zf (Q.length_limit params) zl succ) succ
  have first {y} (hy : M.mem y t.length) : y = z :=
    Z.1.eq_of_same_members y z (((succ y).mp (len ▸ hy)).resolve_left (empty y))
  refine ⟨t,ht,fun s hs => ⟨?_,?_⟩⟩
  · obtain ⟨γ,hγ⟩ := hs.2.1
    have lt := (hγ γ).mpr (.inr (fun _ => Iff.rfl))
    intro x hx
    rw [first hx]
    exact ordinal_down_l kp (params.lambda.1.mem zl) (params.lambda.1.mem hs.1)
      (fun a ha => (empty a ha).elim) lt
  · intro y hy
    rw [first hy]
    obtain ⟨a,b,c⟩ := first_row zf empty hs
    obtain ⟨u,v,w⟩ := first_row zf empty ht
    exact ⟨fun x => iff_of_false (a x) (u x),fun x => iff_of_false (b x) (v x),
      fun x => iff_of_false (c x) (w x)⟩

theorem no_columns (ok : d.Valid Z) {t : Q.State M}
    (ht : t.Valid (pairs Z) d.ω d.θ d.L) :
    (State.mk t d.z d.z).Valid (pairs Z) d H α := by
  have sub (A) : M.MemberSubset d.z A := fun a ha => (ok.zero a ha).elim
  have no (i f) : ¬ Entry_d M i f d.z := fun ⟨a,_,ha⟩ => ok.zero a ha
  exact ⟨ht,sub α,ZF.exists_inclusionInjection (ZFC.models_zf_l Z) (pairs Z) (sub d.θ),
    ⟨⟨fun a ha => (ok.zero a ha).elim,fun i f _ e => (no i f e).elim⟩,
      fun i => ⟨fun h => (ok.zero i h).elim,fun ⟨f,e⟩ => (no i f e).elim⟩,
      fun i f e => (no i f e).elim⟩,fun i f e => (no i f e).elim⟩

structure Base (Z : M.Models ZFC) (d : Setup M) : Prop extends Setup.Valid Z d where
  top : ∀ {α H B R}, Stage (pairs Z) d H α B R →
    M.mem d.b B ∧ d.b ≠ d.z ∧ ∀ x, M.mem x B → Entry_d M x d.b R

/-- Choose the zero and the weakest positive condition before choosing
any names. The check base works in every order for every name table. -/
theorem common_base (params : Prep.Parameters (pairs Z) ω θ L E) :
    ∃ z b, ∀ N, Base Z ⟨ω,θ,L,E,z,b,N⟩ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨z,empty,zw⟩ := params.omega.1.1
  have zl := params.lambda.1.transitive θ (mem_hartogs zf params.theta.1 params.lambda) z
    (params.theta.1.transitive ω (params.omega_lt zf) z zw)
  obtain ⟨t,ht,weak⟩ := weakest_graph params empty zl
  obtain ⟨b,code⟩ := (State.mk t z z).code_exists zf
  refine ⟨z,b,fun N => ⟨⟨params,empty⟩,?_⟩⟩
  intro α H B R O
  have ok : (Setup.mk ω θ L E z b N).Valid Z := ⟨params,empty⟩
  have h := no_columns (H := H) (α := α) ok ht
  obtain ⟨bb,bn⟩ := O.pack ok code h
  refine ⟨bb,bn,fun x xb => ?_⟩
  by_cases xn : x = z
  · exact (O.2.2 x b).mpr ⟨xb,bb,.inl xn⟩
  obtain ⟨p,px,hp⟩ := O.unpack xb xn
  exact (O.below ok px hp code h ⟨weak p.graph hp.graph,fun _ _ ⟨v,_,hv⟩ =>
    (empty v hv).elim⟩).2.2

theorem Base.accepted (base : Base Z d) (O : Stage (pairs Z) d H α B R)
    {G} (gen : Generic_d M B R d.z G) : G d.b := by
  obtain ⟨x,gx⟩ := gen.inhabited
  obtain ⟨bb,_,le⟩ := base.top O
  exact gen.upward x d.b gx bb (le x (gen.proper x gx).1)

/-- At stage zero the positive conditions are exactly Q, up to the
extra coding of the empty support and empty table. -/
theorem Stage.zero_iso (O : Stage (pairs Z) d H d.z B R) (ok : d.Valid Z)
    (Q₀ : Q.Presentation (pairs Z) d.ω d.θ d.L C S w) :
    ∃ π, Projection M B R d.z C S w π ∧ GraphMap M B d.z π ∧
      (∀ x, M.mem x B → x ≠ d.z → ∀ a c, Entry_d M x a π → Entry_d M x c π → a = c) ∧
      (∀ a, M.mem a C → a ≠ w → ∃ x, M.mem x B ∧ x ≠ d.z ∧ Entry_d M x a π ∧
        ∀ y, M.mem y B → y ≠ d.z → Entry_d M y a π → y = x) ∧
      ∀ x y, M.mem x B → x ≠ d.z → M.mem y B → y ≠ d.z →
        ∀ a c, Entry_d M x a π → Entry_d M y c π → (Entry_d M y x R ↔ Entry_d M c a S) := by
  obtain ⟨π,proj,map⟩ := O.graph_projection ok Q₀
  refine ⟨π,proj,map,?_,?_,?_⟩
  · intro x xb xn a c xa xc
    obtain ⟨p,px,_⟩ := O.unpack xb xn
    exact graph_code_eq Z.1 ((map x xb xn p px a).mp xa) ((map x xb xn p px c).mp xc)
  · intro a ac an
    obtain ⟨t,ta,ht⟩ := Q₀.unpack ac an
    let p : State M := ⟨t,d.z,d.z⟩
    have hp : p.Valid (pairs Z) d H d.z := no_columns ok ht
    obtain ⟨x,px⟩ := p.code_exists (ZFC.models_zf_l Z)
    obtain ⟨xb,xn⟩ := O.pack ok px hp
    refine ⟨x,xb,xn,(map x xb xn p px a).mpr ta,?_⟩
    intro y yb yn ya
    obtain ⟨q,qy,hq⟩ := O.unpack yb yn
    have eq : q.graph = p.graph := Q.State.Code.unique ((map y yb yn q qy a).mp ya) ta
    have cut : q.Cut (pairs Z) d.z p := ⟨eq,hp.family.1.1,fun i f =>
      ⟨fun h => (ok.zero i (hp.idx h)).elim,fun h => (ok.zero i h.1).elim⟩⟩
    exact qy.eq Z.1 ((cut.unique Z.1 hq.self_cut hp hq) ▸ px)
  · intro x y xb xn yb yn a c xa yc
    obtain ⟨p,px,hp⟩ := O.unpack xb xn
    obtain ⟨q,qy,hq⟩ := O.unpack yb yn
    have pa := (map x xb xn p px a).mp xa
    have qc := (map y yb yn q qy c).mp yc
    exact ⟨fun yx => (proj.mono x a xb xn xa y c ⟨yb,yn,yx⟩ yc).2.2,
      fun ca => (O.below ok qy hq px hp
        ⟨Q₀.le qc pa ca,fun i _ h => (ok.zero i (hp.idx h)).elim⟩).2.2⟩

end Erdos739.Direct
