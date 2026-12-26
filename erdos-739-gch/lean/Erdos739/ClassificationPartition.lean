module

public import Erdos739.ClassificationRecursion

@[expose] public section

/-! # The common bound and the positive tags of Lemma 6

Regularity of λ bounds the witnesses for all negative slots at once. Decisions at the
other slots survive every later labelling whose new labels are above
the slot index. -/

namespace Erdos739.Direct.Classification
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
variable {F' G' K' β' γ' π' X' Y' : M.Domain}

variable {root tags : M.Domain}

structure Partition (Z : M.Models ZFC) (setup : Setup M)
    (B R b τ P S α start root γ π tags : M.Domain) : Prop where
  below : Below_d M B R setup.z root start
  label : Labelling (pairs Z) α setup.θ π
  bound : M.mem γ setup.L
  index : ∀ {r : Request M} {m}, r.Tagged (pairs Z) tags m → M.mem r.d m ∧ M.mem m setup.θ
  unique : ∀ {r : Request M} {m n}, r.Tagged (pairs Z) tags m → r.Tagged (pairs Z) tags n → m = n
  decode : ∀ {r q : Request M} {m}, r.Tagged (pairs Z) tags m → q.Tagged (pairs Z) tags m → r = q
  negative : ∀ r : Request M, r.Valid (pairs Z) P setup.L setup.θ →
    (¬ ∃ m, M.mem m setup.θ ∧ r.Tagged (pairs Z) tags m) →
    ∀ v, Below_d M B R setup.z v root → ∀ t l, Occurs S v t l →
      Evidence (pairs Z) B R setup.z b τ P setup.L setup.N π r.d r.s r.w r.k t v → M.mem l γ
  positive : ∀ r : Request M, ∀ m, r.Tagged (pairs Z) tags m →
    ∀ v σ c, Below_d M B R setup.z v root → Labelling (pairs Z) α setup.θ σ →
      AddsAbove π σ m → M.mem c setup.L →
      High (pairs Z) B R setup.z b τ P setup.L setup.N S σ r.d r.s r.w r.k v c

theorem Trace.bound (h : Trace Z K setup.θ) (ok : setup.Valid Z) :
    ∃ γ, M.mem γ setup.L ∧ ∀ i p π c, Record K i p π c → M.mem c setup.L → M.mem c γ := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨X,size,all⟩ := h.bounds
  obtainₛ D,read := ⟪c ∈ X | c ∈ setup.L⟫
  have dl : M.MemberSubset D setup.L := fun c cd => ((read c).mp cd).2
  have dx : M.MemberSubset D X := fun c cd => ((read c).mp cd).1
  obtain ⟨γ,gl,bd⟩ := Prep.strict_bound ok.params.regular.2 dl
    (mem_hartogs zf ok.params.theta.1 ok.params.lambda) (Prep.restrict_bound zf dx size)
  exact ⟨γ,gl,fun i p π c e cl => bd c ((read c).mpr ⟨all i p π c e,cl⟩)⟩

theorem label_lt (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (graph : GraphTables M B setup.z T S) (vb : M.mem v B) (vn : v ≠ setup.z)
    (occ : Occurs S v t l) : M.mem l setup.L := by
  obtain ⟨p,pv,hp⟩ := O.unpack vb vn
  have len := ok.params.lambda.1.mem hp.graph.1
  obtain ⟨tl,lt⟩ := hp.graph.tops.label len (((graph v vb vn p pv).2 t l).mp occ)
  exact ok.params.lambda.1.transitive _ hp.graph.1 _ (len.transitive _ tl _ lt)

theorem classify (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (graph : GraphTables M B setup.z T S) (tt : Timetable (pairs Z) P setup.L setup.θ J U)
    (sb : M.mem start B) (sn : start ≠ setup.z) (b τ : M.Domain) :
    ∃ root γ π tags, Partition Z setup B R b τ P S α start root γ π tags := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨K,h⟩ := play_exists O ok tt sb sn b τ S
  obtain ⟨F,G,v,sf,sg⟩ := h.trace.project
  have lc := h.labels v sg (fun _ => id)
  obtain ⟨π,un,lab⟩ := lc.union ok.params
  obtain ⟨D,hist⟩ := h.fusion v sf (fun _ => id)
  obtain ⟨root,rs,low,_⟩ := hist.bound O ok (fun _ => id) sb sn
  obtain ⟨γ,gl,bd⟩ := h.trace.bound ok
  obtainₛ A,read := ⟪i ∈ setup.θ | ∃ p σ, Record(K,i,p,σ,setup.L)⟫
  obtain ⟨tags,spec⟩ := tt.tags A
  have row {i p σ c} (e : Record K i p σ c) :
      Below_d M B R setup.z root p ∧ AddsAbove σ π i ∧
      Decision (pairs Z) B R setup.z b τ P setup.L setup.θ setup.N S α J U i p σ c :=
    ⟨low i p ((v.2.2.1 i p).mpr ⟨σ,c,e⟩),
      lc.extends_slot ok.params un ((v.2.2.2 i σ).mpr ⟨p,c,e⟩),
      (h.read v e).2.2.2.2.2⟩
  refine ⟨root,γ,π,tags,rs,lab,gl,fun tag => tt.bounds (((spec _ _).mp tag).1),
    fun x y => tt.unique (((spec _ _).mp x).1) (((spec _ _).mp y).1),
    fun x y => tt.decode (((spec _ _).mp x).1) (((spec _ _).mp y).1),?_,?_⟩
  · intro r valid neg w wr t l occ ev
    obtain ⟨i,slot⟩ := tt.total r valid
    have it := (tt.bounds slot).2
    obtain ⟨p,σ,c,e⟩ := h.trace.total i it
    obtain ⟨rp,above,dec⟩ := row e
    rcases dec with ⟨cl,no⟩ | ⟨eq,_⟩
    · have cg := bd i p σ c e cl
      have ll := label_lt O ok graph wr.1 wr.2.1 occ
      rcases ok.params.lambda.1.compare_eq_l Z.1 cl ll with eq | lt | lt
      · exact eq ▸ cg
      · have wp := below_trans_l O.order (h.read v e).1.1 wr rp
        exact (no _ _ _ _ slot ⟨w,t,l,wp,occ,lt,ev.restrict above.1⟩).elim
      · exact (ok.params.lambda.1.mem gl).transitive c cg l lt
    · subst c
      exact (neg ⟨i,it,(spec r i).mpr ⟨slot,(read i).mpr ⟨it,p,σ,e⟩⟩⟩).elim
  · intro r i tag w σ c wr legal extra cl
    obtain ⟨slot,ia⟩ := (spec r i).mp tag
    obtain ⟨_,p,ρ,e⟩ := (read i).mp ia
    obtain ⟨rp,above,dec⟩ := row e
    rcases dec with ⟨ll,_⟩ | ⟨_,yes⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP zf) _ ll).elim
    exact yes _ _ _ _ slot w σ c (below_trans_l O.order (h.read v e).1.1 wr rp)
      legal (above.trans extra) cl

end Erdos739.Direct.Classification
