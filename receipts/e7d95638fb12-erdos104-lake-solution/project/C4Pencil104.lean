import C4Price104
import C4Mix104

/-! Simultaneous control at all places under real recombination. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] [CharZero F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}


variable {D C : ℝ} {x y : K}

theorem Toll.cap (a : Toll S v C x) (b : Toll S v D y) (le : C+D ≤ B) :
    Erdos104C4.cap S v B (x,y) := by
  obtain ⟨t,e,h⟩ := a.amount
  obtain ⟨u,f,k⟩ := b.amount
  refine ⟨fun p hp => ⟨a.outside p hp,b.outside p hp⟩, fun p => t p+u p,?_,?_⟩
  · rw [sum_add_distrib]; linarith only [e,f,le]
  intro p hp
  obtain ⟨i,j⟩ := h p hp
  obtain ⟨l,r⟩ := k p hp
  exact ⟨add_nonpos i l,(v p).filter.down (add_le_of_nonpos_right l) j,
    (v p).filter.down (add_le_of_nonpos_left i) r⟩

theorem Toll.constant (v : P → LocalOrder K) (c : K) (h : ∀ p, (v p).filter.high 0 c) :
    Toll S v 0 c :=
  ⟨fun p _ => h p,fun _ => 0, by simp, fun _ _ => ⟨le_rfl,h _⟩⟩

namespace Local
open Cusp

abbrev mirror (axis : Bool) (z : Pt K) := (Strata.coord (!axis) z, Strata.coord axis z)

def mix {R : Type} [CommRing R] (u : R) (m : ℕ) (x y : R) :=
  (1+u*m)*x + (1-u*m)*y

theorem units (v : LocalOrder K) {u : K} (h : high v 0 u) (m : ℕ) :
    high v 0 (1+u*m) ∧ high v 0 (1-u*m) := by
  have t := v.filter.mul h (nat_high v.filter m)
  rw [add_zero] at t
  exact ⟨v.filter.add v.filter.one t,sub_high v.filter.one t⟩

theorem toll_mix (a : Toll S v D x) (b : Toll S v D y) {u : K}
    (h : ∀ p, high (v p) 0 u) (m : ℕ) : Toll S v (D+D) (mix u m x y) := by
  have c := Toll.constant (S:=S) v _ fun p => (units (v p) (h p) m).1
  have d := Toll.constant (S:=S) v _ fun p => (units (v p) (h p) m).2
  simpa only [zero_add,mix] using (c.mul a).add (d.mul b)

theorem high_mix (v : LocalOrder K) {u x y z w : K} (h : high v 0 u)
    (m : ℕ) (a : high v D (x-z)) (b : high v D (y-w)) :
    high v D (mix u m x y - mix u m z w) := by
  unfold mix
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  simpa only [zero_add] using v.filter.add (v.filter.mul (units v h m).1 a)
    (v.filter.mul (units v h m).2 b)

structure Pencil (S : Finset P) (v : P → LocalOrder K) (D : ℝ)
    (sl : RealSlice F) (ev : A →+* F) (axis : Bool) (t : Four K) (j : Velocity.Jet F) where
  pos : A
  vel : Fin 4 → A
  posId : (pos:K) = t.u.2
  velId : ∀ k, (vel k:K) = (t.d k).2
  posEv : ev pos = Strata.coord axis j.x
  v0 : ev (vel 0) = Strata.coord axis j.v
  w1 : ev (vel 1) = Strata.coord axis j.w
  v2 : ev (vel 2) = Strata.coord axis (Mix.conj sl j.v)
  w3 : ev (vel 3) = Strata.coord axis (Mix.conj sl j.w)
  paid : Toll S v D (pos:K)
  cost : ∀ k, Toll S v D (vel k:K)

namespace Pencil
variable {axis : Bool} {t t' : Four K} {j j' : Velocity.Jet F}
    (f : Pencil S v D sl ev axis t j) (g : Pencil S v D sl ev axis t' j')

abbrev row (u : A) (m : ℕ) (k l : Fin 4) := (f.pos,mix u m (f.vel k) (f.vel l))

omit [CharZero F] in
theorem projectV (u : A) (m : ℕ) :
    specializeAt ev (f.row u m 0 2) = pairV axis (Mix.jet sl (ev u) m j) := by
  refine Prod.ext f.posEv ?_
  change ev (mix u m (f.vel 0) (f.vel 2)) = _
  simp only [mix,map_add,map_mul,map_one,map_sub,map_natCast,f.v0,f.v2]
  cases axis <;> rfl

omit [CharZero F] in
theorem projectW (u : A) (m : ℕ) :
    specializeAt ev (f.row u m 1 3) = pairW axis (Mix.jet sl (ev u) m j) := by
  refine Prod.ext f.posEv ?_
  change ev (mix u m (f.vel 1) (f.vel 3)) = _
  simp only [mix,map_add,map_mul,map_one,map_sub,map_natCast,f.w1,f.w3]
  cases axis <;> rfl

omit [CharZero F] in
theorem budget {u : A} (h : ∀ p, high (v p) 0 (u:K)) (m : ℕ) (k l : Fin 4)
    (le : 3*D ≤ B) : cap S v B (lift (f.row u m k l)) := by
  have cost := toll_mix (f.cost k) (f.cost l) h m
  have e : ((mix u m (f.vel k) (f.vel l) : A):K) = mix (u:K) m (f.vel k) (f.vel l) := by
    simp [mix]
  change cap S v B ((f.pos:K),((mix u m (f.vel k) (f.vel l):A):K))
  rw [e]
  exact f.paid.cap cost (by linarith only [le])

omit [CharZero F] in
theorem touch {u : A} (h : ∀ p, high (v p) 0 (u:K)) (m : ℕ) (k l : Fin 4)
    (a : P → ℝ) {i : I} (ok : a (s.place i) ≤ s.shift (s.place i))
    (hi : 0 ≤ s.h i) (r : slow (profile s v a) i t t') :
    s.touch v i (lift (f.row u m k l)) (lift (g.row u m k l)) := by
  let w := v (s.place i)
  have u₁ : high w (s.h i/1000-s.shift (s.place i)) (t.u.2-t'.u.2) :=
    w.filter.down (show _ ≤ -a (s.place i)+s.h i by linarith only [hi,ok]) r.1.2
  have u₂ := high_mix w (h _) m (r.2 k) (r.2 l)
  have u₃ := w.filter.down (show s.h i/1000-s.shift (s.place i) ≤
      -a (s.place i)+s.h i/1000 by linarith only [ok]) u₂
  unfold Steps.touch fine
  simpa [row,lift,mix,f.posId,g.posId,f.velId,g.velId]
    using And.intro u₁ u₃

end Pencil

/-- Spatial coordinates on the real ground fiber. Axis true chooses the
first split coordinate as the deep one. -/
structure Floor (S : Finset P) (v : P → LocalOrder K) (D : ℝ)
    (ev : A →+* F) (axis : Bool) (t : Four K) (z : Pt F) where
  b : Pt A
  map : specializeAt ev b = z
  pos : t.u = mirror axis (lift b)
  cost : cap S v D (lift b)

omit [CharZero F] in
theorem Floor.touch {axis : Bool} {t t' : Four K} {z z' : Pt F}
    (f : Floor S v D ev axis t z) (g : Floor S v D ev axis t' z')
    (a : P → ℝ) {i : I} (ok : |a (s.place i)| ≤ s.shift (s.place i))
    (r : near (profile s v a) i t t') : s.touch v i (lift f.b) (lift g.b) := by
  let w := v (s.place i)
  have l := abs_le.mp ok
  have u := w.filter.down (show s.h i/1000-s.shift (s.place i) ≤
      a (s.place i)+s.h i/1000 by linarith only [l.1]) r.1
  have v := w.filter.down (show s.h i/1000-s.shift (s.place i) ≤
      -a (s.place i)+s.h i/1000 by linarith only [l.2]) r.2
  change w.filter.high _ (t.u.1-t'.u.1) at u
  change w.filter.high _ (t.u.2-t'.u.2) at v
  rw [f.pos,g.pos] at u v
  cases axis
  · exact ⟨u,v⟩
  · exact ⟨v,u⟩

theorem cap.weaken {p : Pt K} (h : cap S v D p) (le : D ≤ B) : cap S v B p := by
  obtain ⟨t,e,k⟩ := h.localize
  exact ⟨h.outside,t,le_trans (neg_le_neg le) e,k⟩

def floorSheet {axis : Bool} {t : Y → Four K} {t' : Z → Four K}
    {z : Y → Pt F} {z' : Z → Pt F}
    (f : ∀ y, Floor S v D ev axis (t y) (z y)) (g : ∀ x, Floor S v D ev axis (t' x) (z' x))
    (le : D ≤ B) (a : P → ℝ) (ok : ∀ j ∈ S, |a j| ≤ s.shift j) :
    Sheet s v ev (fun i y x => near (profile s v a) i (t y) (t' x)) z z' where
  u := fun y => (f y).b
  z := fun x => (g x).b
  left := fun y => (f y).map
  right := fun x => (g x).map
  capU := fun y => cap.weaken (f y).cost le
  capZ := fun x => cap.weaken (g x).cost le
  touch := fun i hi y x => (f y).touch (g x) a (ok _ (s.here i hi))

variable {p : X → Four K} {q : Y → Four K} {r : Z → Four K}
    {M : I → X → Prop} {N : I → Y → Prop} {O : I → Z → Prop}

/-- Uniformity of the coefficient height does not depend on the size of
the finite table or the chosen natural m. -/
theorem sheets {J' : Realization F H} {A' : Subring K} {ev' : A' →+* F}
    {jp : X → Velocity.Jet F} {jq : Y → Velocity.Jet F} {jr : Z → Velocity.Jet F}
    {jc : X → Y → Z → Velocity.Jet F} {axis : Bool} {u : A'}
    (t : Table J' sl n) (cx : ComplexSpeeds J' jp jq jr jc)
    (hu : ev' u ≠ 0) (anti : sl.star (ev' u) = -ev' u)
    (integral : ∀ j, high (v j) 0 (u:K))
    (hp : ∀ x, Floor S v D ev axis (p x) (J.p x))
    (hq : ∀ y, Floor S v D ev axis (q y) (J.q y))
    (hr : ∀ z, Floor S v D ev axis (r z) (J.r z))
    (fq : ∀ y, Pencil S v C sl ev' axis (q y) (jq y))
    (fr : ∀ z, Pencil S v C sl ev' axis (r z) (jr z))
    (le : D ≤ B) (le' : 3*C ≤ B) (a : P → ℝ) (ok : ∀ j ∈ S, |a j| ≤ s.shift j)
    (ht : ∀ i ∈ L, 0 ≤ s.h i)
    (bx : ∀ x, mass L w (fun i => M i x) ≤ B)
    (by' : ∀ y, mass L w (fun i => N i y) ≤ B)
    (bz : ∀ z, mass L w (fun i => O i z) ≤ B) :
    Nonempty (Sheets (menu (profile s v a) p q r M N O H) s v J J' sl ev ev') := by
  obtain ⟨m,spd⟩ := (Speeds.realize t cx hu anti).exists
  have kt : ∀ i ∈ L, a (s.place i) ≤ s.shift (s.place i) :=
    fun i hi => (abs_le.mp (ok _ (s.here _ hi))).2
  refine ⟨⟨bx,by',bz,floorSheet hq hr le a ok,floorSheet hr hp le a ok,
    floorSheet hp hq le a ok,_,_,_,_,spd,axis,?_,?_⟩⟩
  · exact ⟨fun y => (fq y).row u m 0 2, fun z => (fr z).row u m 0 2,
      fun y => (fq y).projectV u m, fun z => (fr z).projectV u m,
      fun y => (fq y).budget integral _ _ _ le', fun z => (fr z).budget integral _ _ _ le',
      fun i hi y z => (fq y).touch (fr z) integral _ _ _ a (kt i hi) (ht i hi)⟩
  · exact ⟨fun y => (fq y).row u m 1 3, fun z => (fr z).row u m 1 3,
      fun y => (fq y).projectW u m, fun z => (fr z).projectW u m,
      fun y => (fq y).budget integral _ _ _ le', fun z => (fr z).budget integral _ _ _ le',
      fun i hi y z => (fq y).touch (fr z) integral _ _ _ a (kt i hi) (ht i hi)⟩

end Local
end
end Erdos104C4
