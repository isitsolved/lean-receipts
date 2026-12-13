import C4Raw104

namespace Erdos104C4.Link
open Finset Erdos104.OrderDet Erdos104.A2 Local UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets
noncomputable section
open scoped Classical
variable {K F X Y Z α E : Type} [Field K] [Field F]
    {I : Type*} {S : Finset I} {v : I → LocalOrder K} {B D : ℝ}
    {sl : RealSlice F} {H : X → Y → Z → Prop} {k : ℕ}
    {V : Finset α} {A : Finset E} {s : E → Finset α} {w : K ≃+* K}
    {P : α → K × K} {C : E → K × K} {f : Duo α K} {g : Duo E K}
    {J : Realization F H}

def ambient (ev : K →+* F) : (⊤ : Subring K) →+* F :=
  ev.comp (⊤ : Subring K).subtype

def see (ev : K →+* F) (u : K × K) : Pt F := (ev u.1,ev u.2)

theorem observe (ev : K →+* F) (u : K × K) :
    Sample (ambient ev) u (see ev u) :=
  ⟨(⟨u.1,Subring.mem_top _⟩,⟨u.2,Subring.mem_top _⟩),rfl,rfl⟩

def port (ev : K →+* F) (f : Duo α K) (i : α) : Jet F :=
  ⟨see ev (f 0 i 0),see ev (f 0 i 1),see ev (f 1 i 1)⟩

theorem samples (ev : K →+* F) (ok : ∀ x, ev (w x) = sl.star (ev x)) (i : α) :
    Twin sl (ambient ev) (tube w f i) (port ev f i) := by
  have a (u : K × K) : Sample (ambient ev) (reflect w u) (Mix.conj sl (see ev u)) := by
    have e : Mix.conj sl (see ev u) = see ev (reflect w u) := by
      simp only [Mix.conj,see,reflect,ok]
    rw [e]
    exact observe _ _
  exact ⟨observe _ (f 0 i 0),observe _ (f 0 i 1),observe _ (f 1 i 1),
    a (f 0 i 1),a (f 1 i 1)⟩

structure Ground (l : Seats V A s H) (P : α → K × K) (C : E → K × K)
    (ev : K →+* F) (J : Realization F H) : Prop where
  p : ∀ x, see ev (P (l.p x)) = J.p x
  q : ∀ y, see ev (P (l.q y)) = J.q y
  r : ∀ z, see ev (P (l.r z)) = J.r z
  c : ∀ x y z, H x y z → see ev (C (l.c x y z)) = J.c x y z

variable {l : Seats V A s H} {ev : K →+* F}

theorem ground (d : Frame V A s P C f g k w) (r : Ground l P C ev J) :
    Local.Base (ambient ev) (linked d l) J := by
  constructor
  · intro x
    rw [←r.p]
    simpa only [linked,tube,d.raw.vert 0 _ (l.vertP x)] using observe ev (P (l.p x))
  · intro y
    rw [←r.q]
    simpa only [linked,tube,d.raw.vert 0 _ (l.vertQ y)] using observe ev (P (l.q y))
  · intro z
    rw [←r.r]
    simpa only [linked,tube,d.raw.vert 0 _ (l.vertR z)] using observe ev (P (l.r z))
  intro x y z h
  rw [←r.c x y z h]
  simpa only [linked,tube,d.raw.edge 0 _ (l.edge x y z h)] using observe ev (C (l.c x y z))

theorem port_speed (ev : K →+* F) {i : α} {e : E} (t : Fin 2)
    (a : f t i 0 = f 0 i 0) (b : g t e 0 = g 0 e 0) :
    speed (port ev f i).x (port ev g e).x (see ev (f t i 1)) (see ev (g t e 1)) =
      ev (change (f t i) (g t e)) := by
  simp only [port,speed,see,change,a,b,map_add,map_mul,map_sub]

theorem linear {u c : ℕ → K × K} (h : Erdos104.A2.passes k u c) (hk : 1 < k) :
    change u c = 0 := by
  simpa [change,Finset.sum_range_succ,add_comm,mul_comm] using h 1 hk

theorem speeds (d : Frame V A s P C f g k w) (r : Ground l P C ev J) (hk : 1 < k) :
    ComplexSpeeds J (fun x => port ev f (l.p x)) (fun y => port ev f (l.q y))
      (fun z => port ev f (l.r z)) (fun x y z => port ev g (l.c x y z)) := by
  constructor
  · intro x
    simp only [port,d.raw.vert _ _ (l.vertP x),r.p]
  · intro y
    simp only [port,d.raw.vert _ _ (l.vertQ y),r.q]
  · intro z
    simp only [port,d.raw.vert _ _ (l.vertR z),r.r]
  · intro x y z h
    simp only [port,d.raw.edge _ _ (l.edge x y z h),r.c _ _ _ h]
  intro x y z h
  have he := l.edge x y z h
  have e := l.labels x y z h
  have hv {i} (hi : i ∈ s (l.c x y z)) : i ∈ V := by
    rcases (e _).mp hi with rfl|rfl|rfl
    · exact l.vertP x
    · exact l.vertQ y
    exact l.vertR z
  have t (i) (hi : i ∈ s (l.c x y z)) : tangent (port ev f i) (port ev g (l.c x y z)) := by
    have u (a : Fin 2) := port_speed (f:=f) (g:=g) ev (i:=i) (e:=l.c x y z) a
      (by rw [d.raw.vert _ _ (hv hi),d.raw.vert _ _ (hv hi)])
      (by rw [d.raw.edge _ _ he,d.raw.edge _ _ he])
    have o (a) := (u a).trans ((congrArg ev (linear (d.raw.conv a _ he _ hi) hk)).trans (map_zero ev))
    exact ⟨o 0,o 1⟩
  refine ⟨t _ ((e _).mpr (.inl rfl)),t _ ((e _).mpr (.inr (.inl rfl))),
    t _ ((e _).mpr (.inr (.inr rfl))),?_⟩
  obtain ⟨u,hu,a,ha,b,hb,c,hc,nz⟩ := d.raw.full _ he
  have ok {i} (hi : i ∈ s (l.c x y z)) :
      port ev f i ∈ [port ev f (l.p x),port ev f (l.q y),port ev f (l.r z)] := by
    rcases (e _).mp hi with rfl|rfl|rfl <;> simp
  have coord {i j} (hi : i ∈ s (l.c x y z)) (hj : j ∈ s (l.c x y z)) :
      slope (port ev f i) (port ev f j) = ev (change (f 0 i) (f 0 j)) ∧
      tilt (port ev f i) (port ev f j) = ev (change (f 1 i) (f 1 j)) := by
    refine ⟨port_speed ev 0 rfl rfl,port_speed ev 1 ?_ ?_⟩
    · rw [d.raw.vert _ _ (hv hi),d.raw.vert _ _ (hv hi)]
    rw [d.raw.vert _ _ (hv hj),d.raw.vert _ _ (hv hj)]
  refine ⟨_,_,_,_,ok hu,ok ha,ok hb,ok hc,?_⟩
  rw [(coord hu ha).1,(coord hu ha).2,(coord hb hc).1,(coord hb hc).2,
    ←map_mul,←map_mul]
  exact ev.injective.ne nz

def physical (d : Frame V A s P C f g k w) (r : Ground l P C ev J) (hk : 1 < k)
    (ok : ∀ x, ev (w x) = sl.star (ev x)) (u : K) (nz : ev u ≠ 0)
    (anti : sl.star (ev u) = -ev u) (integ : ∀ p, (v p).filter.high 0 u) :
    Local.Physical sl (ambient ev) (linked d l) J v where
  p x := port ev f (l.p x)
  q y := port ev f (l.q y)
  r z := port ev f (l.r z)
  c x y z := port ev g (l.c x y z)
  ranks := speeds d r hk
  mid _ := samples ev ok _
  right _ := samples ev ok _
  u := ⟨u,Subring.mem_top _⟩
  nz := nz
  anti := anti
  integral := integ

end
end Erdos104C4.Link
#print axioms Erdos104C4.Link.physical
