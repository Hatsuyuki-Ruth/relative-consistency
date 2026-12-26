module

public import Erdos739.PrepDense

@[expose] public section

/-!
# Interpreting a ground condition in the extension

Both tables and the strengthened separation requirement are absolute
along the check map. In particular, each lifted condition is valid before
any assumption about the cardinality of the old λ in the extension.
-/

namespace Erdos739.Prep
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
open Erdos739.Forcing
variable {ω θ L E B R z : M.Domain} {G : M.Domain → Prop}
  (r : Run M B R z G) (O : ProductOrder (pairs r.zfc) ω θ L E B R z)
  (params : Parameters (pairs r.zfc) ω θ L E)
variable {t a j c F : M.Domain} {p q : State M}

noncomputable def State.up (p : State M) : State r.N :=
  ⟨r.j p.height, r.j p.support, r.j p.rows, r.j p.length, r.j p.guesses⟩

theorem up_subset {X Y} (h : M.MemberSubset X Y) : r.N.MemberSubset (r.j X) (r.j Y) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := (r.full X x).mp hx
  exact r.mem.mpr (h _ ha)

theorem up_triple (h : Triple t a j c) : Triple (M := r.N) (r.j t) (r.j a) (r.j j) (r.j c) := by
  obtain ⟨v, tv, vc⟩ := h
  exact ⟨r.j v, image_kpair_l (N := r.N) r.j r.full tv, image_kpair_l (N := r.N) r.j r.full vc⟩

theorem up_code {x} (h : p.Code x) : (p.up r).Code (r.j x) := by
  obtain ⟨u,v,xp,hu,hv⟩ := h
  exact ⟨r.j u, r.j v, image_kpair_l (N := r.N) r.j r.full xp, up_triple r hu,
    image_kpair_l (N := r.N) r.j r.full hv⟩

theorem up_cell (h : Cell F a j c) : Cell (M := r.N) (r.j F) (r.j a) (r.j j) (r.j c) := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨r.j t, r.mem.mpr ht, up_triple r h⟩

theorem pull_cell {x i k} (h : Cell (M := r.N) (r.j F) x i k) :
    ∃ a j c, Cell F a j c ∧ r.j a = x ∧ r.j j = i ∧ r.j c = k := by
  obtain ⟨s, hs, v, sv, vk⟩ := h
  obtain ⟨t, ht, rfl⟩ := (r.full F s).mp hs
  have kp := ZF.modelsKP (ZFC.models_zf_l r.zfc)
  obtain ⟨a, u, tu, ax, rfl⟩ := image_kpair_pull_l kp r.extZ.1 r.j r.inj r.full sv
  obtain ⟨j, c, uc, ji, ck⟩ := image_kpair_pull_l kp r.extZ.1 r.j r.inj r.full vk
  exact ⟨a, j, c, ⟨t, ht, u, tu, uc⟩, ax, ji, ck⟩

theorem at_ground : Cell (M := r.N) (r.j F) (r.j a) (r.j j) (r.j c) ↔ Cell F a j c := by
  refine ⟨fun h => ?_, up_cell r⟩
  obtain ⟨x,i,k,cell,hx,hi,hk⟩ := pull_cell r h
  exact r.inj hx ▸ r.inj hi ▸ r.inj hk ▸ cell

theorem up_single (h : Single F) : Single (M := r.N) (r.j F) := by
  intro a j c k ac ak
  obtain ⟨x,i,u,hx,rfl,rfl,rfl⟩ := pull_cell r ac
  obtain ⟨y,l,v,hy,eq,el,rfl⟩ := pull_cell r ak
  exact congrArg r.j (h x i u v hx (r.inj eq ▸ r.inj el ▸ hy))

theorem up_rect {d A} (rect : Rectangle d A F E) :
    Rectangle (M := r.N) (r.j d) (r.j A) (r.j F) (r.j E) := by
  refine ⟨?_, ?_, up_single r rect.2.2.1, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := (r.full F t).mp ht
    obtain ⟨x,hx,i,hi,k,hk,code⟩ := rect.1 s hs
    exact ⟨_, r.mem.mpr hx, _, r.mem.mpr hi, _, r.mem.mpr hk, up_triple r code⟩
  · intro x hx i hi
    obtain ⟨a,ha,rfl⟩ := (r.full A x).mp hx
    obtain ⟨j,hj,rfl⟩ := (r.full d i).mp hi
    obtain ⟨c, cell⟩ := rect.2.1 a ha j hj
    exact ⟨r.j c, up_cell r cell⟩
  · intro x y j c xc yc i ij k xk
    obtain ⟨a,l,v,av,rfl,rfl,rfl⟩ := pull_cell r xc
    obtain ⟨b,m,w,bw,rfl,em,ew⟩ := pull_cell r yc
    obtain ⟨a',s,u,au,ea,rfl,rfl⟩ := pull_cell r xk
    exact up_cell r (rect.2.2.2 a b l v av (r.inj em ▸ r.inj ew ▸ bw)
      s (r.mem.mp ij) u (r.inj ea ▸ au))

theorem up_tri {l} (tri : Guesses l F) : Guesses (M := r.N) (r.j l) (r.j F) := by
  refine ⟨?_, ?_, up_single r tri.2.2⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := (r.full F t).mp ht
    obtain ⟨x,hx,i,hi,k,hk,code⟩ := tri.1 s hs
    exact ⟨_, r.mem.mpr hx, _, r.mem.mpr hi, _, r.mem.mpr hk, up_triple r code⟩
  · intro x hx i hi
    obtain ⟨a,ha,rfl⟩ := (r.full l x).mp hx
    obtain ⟨j,hj,rfl⟩ := (r.full a i).mp hi
    obtain ⟨c, cell⟩ := tri.2.1 a ha j hj
    exact ⟨r.j c, up_cell r cell⟩

theorem up_valid (h : p.Valid (pairs r.zfc) ω θ L E) :
    (p.up r).Valid (pairs r.extZ) (r.j ω) (r.j θ) (r.j L) (r.j E) := by
  obtain ⟨f, hf⟩ := h.2.2.1
  exact ⟨r.mem.mpr h.1, up_subset r h.2.1, ⟨r.j f, image_injection_l (N := r.N) r.j r.inj r.full hf⟩,
    up_rect r h.rect, r.mem.mpr h.len, up_tri r h.tri⟩

theorem up_extends (h : q.Extends p) : (q.up r).Extends (p.up r) := by
  refine ⟨up_subset r h.1, up_subset r h.2.1, up_subset r h.2.2.1,
    up_subset r h.2.2.2.1, up_subset r h.2.2.2.2.1, ?_⟩
  intro x hx y hy i hi ni k xk yk
  obtain ⟨a,j,c,ac,rfl,rfl,rfl⟩ := pull_cell r (F := q.rows) xk
  obtain ⟨b,l,v,bv,rfl,el,ev⟩ := pull_cell r (F := q.rows) yk
  exact congrArg r.j (h.2.2.2.2.2 a (r.mem.mp hx) b (r.mem.mp hy) j (r.mem.mp hi)
    (fun hj => ni (r.mem.mpr hj)) c ac (r.inj el ▸ r.inj ev ▸ bv))

def Lifted (p : State r.N) : Prop := ∃ s, Chosen G s ∧ s.up r = p

include O

theorem lifted_valid (p : State r.N) (cp : Lifted r p) :
    p.Valid (pairs r.extZ) (r.j ω) (r.j θ) (r.j L) (r.j E) := by
  obtain ⟨s,cs,rfl⟩ := cp
  exact up_valid r (chosen_valid r O s cs)

theorem lifted_directed : Directed (Lifted r) := by
  rintro _ ⟨p,cp,rfl⟩ _ ⟨q,cq,rfl⟩
  obtain ⟨s,cs,sp,sq⟩ := chosen_directed r O p cp q cq
  exact ⟨s.up r, ⟨s, cs, rfl⟩, up_extends r sp, up_extends r sq⟩

end Erdos739.Prep
