module

public import Erdos739.DirectSlots

@[expose] public section

/-! # Lemma 6. Distinct slots for all requests

Both prefixes are countable graphs on θ. CH gives one injection U
covering them, and the pairing J from the bookkeeping argument puts
each request at a distinct index at least d + 1. -/

namespace Erdos739.Direct.Classification
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open Erdos739.Forcing

universe u
variable {M : Structure.{u}}
variable {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {Z : M.Models ZFC}
  {ω θ L E P J U F V A T S X Y W : M.Domain} {r q : Request M}
  {a b c d e f g h i j k m n s t u v w x y α β δ ξ η : M.Domain}

section
variable (I : 𝒞.Interpretation M)

set_predicate Allocated / allocated_m[𝒞] (J U d s w k m) in M using I :=
  ⟪∃ a b c e v δ, pairIn(s,a,U) ∧ pairIn(w,b,U) ∧ Packed(J,a,b,c) ∧
    Packed(J,d,k,e) ∧ Packed(J,c,e,v) ∧ Formula.satisfies_isSuccessor_iff(δ,d) ∧
    Packed(J,δ,v,m)⟫

end

def AtSlot (I : 𝒞.Interpretation M) (J U : M.Domain) (r : Request M) (m : M.Domain) : Prop :=
  Allocated I J U r.d r.s r.w r.k m

structure Timetable (I : 𝒞.Interpretation M) (P L θ J U : M.Domain) : Prop where
  total : ∀ r : Request M, r.Valid I P L θ → ∃ m, AtSlot I J U r m
  bounds : ∀ {r m}, AtSlot I J U r m → M.mem r.d m ∧ M.mem m θ
  unique : ∀ {r m n}, AtSlot I J U r m → AtSlot I J U r n → m = n
  decode : ∀ {r q m}, AtSlot I J U r m → AtSlot I J U q m → r = q

theorem prefix_codes (params : Prep.Parameters (pairs Z) ω θ L E)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l)) :
    ∃ V U, M.IsSetInjectionFromTo (pairs Z) U V θ ∧
      ∀ d, M.mem d θ → ∀ Y, M.MemberSubset Y θ →
        ∀ f, M.IsSetFunctionFromTo (pairs Z) f d Y → M.mem f V := by
  have zf := ZFC.models_zf_l Z
  let I := pairs Z
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I zf params.omega,ZF.exists_inclusionInjection zf I (fun _ => id)⟩
  have ch A (pow : M.IsPowerSetOf A ω) : M.CardinalLessOrEqual I A θ := by
    obtain ⟨j,bij⟩ := Prep.ground_gch Z gch ω ω A θ params.omega inf pow params.theta
    exact ⟨j,bij.1⟩
  have self : M.CardinalLessOrEqual I θ θ := ZF.exists_inclusionInjection zf I (fun _ => id)
  obtain ⟨X,square⟩ := ZF.exists_cartesianProduct zf I θ θ
  obtain ⟨V,⟨U,inj⟩,all⟩ := Prep.countable_subsets params ch (params.product square self self)
  refine ⟨V,U,inj,fun d dt Y sub f fn => ?_⟩
  have small := params.graph_small square dt sub fn
  exact all f small.1 small.2

theorem timetable (params : Prep.Parameters (pairs Z) ω θ L E)
    (gch : M.SatisfiesSentence (gch_sentence_l kpair_convention_l))
    (rows : Rows (pairs Z) P L θ E) : ∃ J U, Timetable (pairs Z) P L θ J U := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨V,U,inj,all⟩ := prefix_codes params gch
  obtain ⟨X,J,prod,num,late⟩ := bookkeeping_slots params.omega params.infinite
  have pair : Pairing (pairs Z) θ J := ⟨X,prod,num⟩
  refine ⟨J,U,?_,?_,?_,?_⟩
  · rintro r ⟨dt,kt,⟨_,f,_,hf,δ,succ,rest⟩,fn⟩
    have small := Q.succ_lt zf (params.limit zf) dt succ
    have cut := rest.isSetFunctionFromTo (rows.row hf) (params.theta.1.transitive _ small)
    obtain ⟨a,at',sa⟩ := inj.1.2.2 r.s (all δ small E params.even_sub _ cut)
    obtain ⟨b,bt,wb⟩ := inj.1.2.2 r.w (all r.d dt θ (fun _ => id) _ fn)
    obtain ⟨c,ct,ab⟩ := pair.pack at' bt
    obtain ⟨e,et,dk⟩ := pair.pack dt kt
    obtain ⟨v,vt,ce⟩ := pair.pack ct et
    obtain ⟨m,_,dv⟩ := pair.pack small vt
    exact ⟨m,a,b,c,e,v,δ,sa,wb,ab,dk,ce,succ,dv⟩
  · rintro r m ⟨_,_,_,_,v,δ,_,_,_,_,_,succ,dv⟩
    have dm := late δ v m dv r.d succ.predecessor_mem
    obtain ⟨_,_,xm⟩ := dv
    exact ⟨dm,num.1.output_mem_of_pairMember xm⟩
  · rintro r m n ⟨a,b,c,e,v,δ,sa,wb,ab,dk,ce,sd,dv⟩
      ⟨a',b',c',e',v',δ',sa',wb',ab',dk',ce',sd',dv'⟩
    have ea := inj.1.1.2 _ _ _ sa sa'
    have eb := inj.1.1.2 _ _ _ wb wb'
    subst a' b'
    have ec := pair.unique ab ab'
    have ee := pair.unique dk dk'
    subst c' e'
    have ev := pair.unique ce ce'
    have ed := Z.1.eq_of_same_members δ δ' (fun x => (sd x).trans (sd' x).symm)
    subst v' δ'
    exact pair.unique dv dv'
  · rintro ⟨d,s,w,k⟩ ⟨d',s',w',k'⟩ m ⟨a,b,c,e,v,_,sa,wb,ab,dk,ce,_,dv⟩
      ⟨a',b',c',e',v',_,sa',wb',ab',dk',ce',_,dv'⟩
    have eq := (pair.decode dv dv').2
    subst v'
    obtain ⟨rfl,rfl⟩ := pair.decode ce ce'
    obtain ⟨rfl,rfl⟩ := pair.decode dk dk'
    obtain ⟨rfl,rfl⟩ := pair.decode ab ab'
    have es := inj.2 s s' a sa sa'
    have ew := inj.2 w w' b wb wb'
    subst s' w'
    rfl

end Erdos739.Direct.Classification
