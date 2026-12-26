module

public import Erdos739.ClassificationPlay

@[expose] public section

/-! # Running all θ classification steps in the ground model

At limits we use the same common strengthening as Lemma 5 and the union
of the earlier labellings. Every further strengthening preserves the
blank cut before the current move. -/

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
variable {B G N Q b₀ z l p p' start bound R₀ t₀ γ l₀ : M.Domain} {setup : Setup M}
variable {F' G' K' β' γ' π' X' Y' : M.Domain}

theorem Play.next (h : Play Z setup B R b τ P S α J U start K β)
    (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (tt : Timetable (pairs Z) P setup.L setup.θ J U)
    (sb : M.mem start B) (sn : start ≠ setup.z) (bt : M.mem β setup.θ) :
    ∃ t, Move (pairs Z) B R setup.z b τ P setup.L setup.θ setup.N S α J U start K t := by
  have sub := ok.params.theta.1.transitive β bt
  obtain ⟨F,G,v,sf,sg⟩ := h.trace.project
  obtain ⟨σ,un,label⟩ := (h.labels v sg sub).union ok.params
  obtain ⟨D,hist⟩ := h.fusion v sf sub
  obtain ⟨w,ws,low,blank⟩ := hist.bound O ok sub sb sn
  obtain ⟨p,π,γ,pw,legal,above,dec⟩ :=
    decide tt O.order label ws.1 ws.2.1 b τ setup.N S β
  obtain ⟨t,code⟩ := Prep.Triple.exists (ZFC.models_zf_l Z) p π γ
  refine ⟨t,β,p,π,γ,F,G,h.1.2.2,code,v,below_trans_l O.order sb pw ws,?_,?_,legal,
    fun x y seen => above.1 x y ((un.2 x y).mpr seen),
    fun x y e => (above.2 x y e).imp_left (un.2 x y).mp,dec⟩
  · intro j x jx
    exact (below_trans_l O.order (hist.read jx).1.1 pw (low j x jx)).2.2
  · intro δ cut
    obtain ⟨u,uw,_⟩ := O.unpack ws.1 ws.2.1
    obtain ⟨q,qp,_⟩ := O.unpack pw.1 pw.2.1
    exact (Fusion.reserved_iff qp).mpr
      (((Fusion.reserved_iff uw).mp (blank δ cut)).keep (O.le ok qp uw pw.2.2))

theorem play_exists (O : Stage (pairs Z) setup H α B R) (ok : setup.Valid Z)
    (tt : Timetable (pairs Z) P setup.L setup.θ J U)
    (sb : M.mem start B) (sn : start ≠ setup.z) (b τ S : M.Domain) :
    ∃ K, Play Z setup B R b τ P S α J U start K setup.θ := by
  let env := (((((((((((((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push setup.z).push b).push τ).push P).push
    setup.L).push setup.θ).push setup.N).push S).push α).push J).push U).push start
  let φ : BinarySchema 14 :=
    {code := closedₛ (move_m kpair_convention_l (.bound 15) (.bound 14) (.bound 13) (.bound 12)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat g t : φ.denote env g t ↔
      Move (pairs Z) B R setup.z b τ P setup.L setup.θ setup.N S α J U start g t :=
    readₛ move_sat_l (pairs Z) Z.1 ..
  have convert {β K} (rs : M.IsRecursiveSequence (pairs Z) (φ.denote env) K β) :
      Play Z setup B R b τ P S α J U start K β := by
    refine ⟨rs.1,fun i ib t it => ?_⟩
    obtain ⟨g,rest,step⟩ := rs.2 i ib t it
    exact ⟨g,rest,(sat g t).mp step⟩
  obtain ⟨K,rs⟩ := ZFC.transfinite_dependent_choice_l (pairs Z) Z ok.params.omega
    ok.params.theta.1 φ env (by
      intro i g it rs
      obtain ⟨t,step⟩ := (convert rs).next O ok tt sb sn it
      exact ⟨t,(sat g t).mpr step⟩)
  exact ⟨K,convert rs⟩

end Erdos739.Direct.Classification
