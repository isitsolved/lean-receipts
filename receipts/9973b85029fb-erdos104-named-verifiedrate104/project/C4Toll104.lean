import C4Bill104

/-! Pay for simultaneous C3 contacts once per place, on the original table. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}


/-- Scalar pole budget on precisely S, also requiring regularity outside S. -/
structure Toll (S : Finset P) (v : P → LocalOrder K) (B : ℝ) (x : K) : Prop where
  outside : ∀ p ∉ S, (v p).filter.high 0 x
  amount : ∃ t : P → ℝ, -B ≤ ∑ p ∈ S, t p ∧
    ∀ p ∈ S, t p ≤ 0 ∧ (v p).filter.high (t p) x

theorem cap.left {x : Pt K} (h : cap S v B x) : Toll S v B x.1 := by
  obtain ⟨t,e,a⟩ := h.localize
  exact ⟨fun p w => (h.outside p w).1, t, e, fun p w => ⟨(a p w).1,(a p w).2.1⟩⟩

theorem cap.right {x : Pt K} (h : cap S v B x) : Toll S v B x.2 := by
  obtain ⟨t,e,a⟩ := h.localize
  exact ⟨fun p w => (h.outside p w).2, t, e, fun p w => ⟨(a p w).1,(a p w).2.2⟩⟩

namespace Toll

variable {x y : K} {C : ℝ}

theorem binary (a : Toll S v B x) (b : Toll S v C y) {z : K}
    (f : ∀ (m : Filtration K) {α β : ℝ}, α ≤ 0 → β ≤ 0 →
      m.high α x → m.high β y → m.high (α+β) z) : Toll S v (B+C) z := by
  obtain ⟨t,e,h⟩ := a.amount
  obtain ⟨u,g,k⟩ := b.amount
  refine ⟨?_, fun p => t p+u p,?_,?_⟩
  · intro p hp
    simpa using f (v p).filter le_rfl le_rfl (a.outside p hp) (b.outside p hp)
  · rw [sum_add_distrib]; linarith only [e,g]
  intro p hp
  obtain ⟨i,j⟩ := h p hp
  obtain ⟨l,r⟩ := k p hp
  exact ⟨add_nonpos i l, f _ i l j r⟩

theorem add (a : Toll S v B x) (b : Toll S v C y) : Toll S v (B+C) (x+y) :=
  a.binary b fun m _ _ i j r s =>
    m.add (m.down (add_le_of_nonpos_right j) r) (m.down (add_le_of_nonpos_left i) s)

theorem sub (a : Toll S v B x) (b : Toll S v C y) : Toll S v (B+C) (x-y) :=
  a.binary b fun m _ _ i j r s =>
    sub_high (m.down (add_le_of_nonpos_right j) r) (m.down (add_le_of_nonpos_left i) s)

theorem mul (a : Toll S v B x) (b : Toll S v C y) : Toll S v (B+C) (x*y) :=
  a.binary b fun m _ _ _ _ r s => m.mul r s

theorem pow (a : Toll S v B x) (k : ℕ) : Toll S v (k*B) (x^k) := by
  obtain ⟨t,e,h⟩ := a.amount
  refine ⟨?_, fun p => k*t p,?_,?_⟩
  · intro p hp
    simpa using (v p).filter.power (a.outside p hp) k
  · rw [←mul_sum,←mul_neg]
    exact mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
  intro p hp
  obtain ⟨i,j⟩ := h p hp
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) i, (v p).filter.power j _⟩

theorem price (pr : productBound S v) (s : Steps L w S C) (T : I → Prop)
    (a : Toll S v B x) (nx : x ≠ 0) {k : ℝ} (hk : 0 ≤ k)
    (bound : ∀ i ∈ L, T i → (v (s.place i)).filter.high (k*s.h i) x) :
    k * mass L w T ≤ B := by
  obtain ⟨t,e,h⟩ := a.amount
  have est : ∑ p ∈ S, (k*s.localMass T p + t p) ≤ 0 := by
    refine le_trans (sum_le_sum ?_) (pr x nx a.outside)
    intro p hp
    obtain ⟨i,j⟩ := h p hp
    by_cases m : 0 < s.localMass T p
    · obtain ⟨r,hr,rp,t₀,d⟩ := s.find T hp m
      have pay := bound r hr t₀
      rw [rp] at pay
      exact (add_le_of_nonpos_right i).trans
        ((mul_le_mul_of_nonneg_left d hk).trans (Or.resolve_left pay nx))
    · exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_gt m))).trans
        (Or.resolve_left j nx)
  rw [sum_add_distrib,←mul_sum,s.split] at est
  linarith only [e,est]

theorem over (s : Steps L w S C) {D : ℝ} (shift : ∑ p ∈ S, s.shift p ≤ D) (T : I → Prop) (a : Toll S v B x)
    (bound : ∀ i ∈ L, T i →
      ¬ (v (s.place i)).filter.high (s.shift (s.place i)-s.h i/1000) x) :
    mass L w T ≤ 1000*(D+B) := by
  obtain ⟨t,e,h⟩ := a.amount
  have est : ∑ p ∈ S, s.localMass T p ≤ ∑ p ∈ S, 1000*(s.shift p - t p) := by
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨i,j⟩ := h p hp
    by_cases m : 0 < s.localMass T p
    · obtain ⟨r,hr,rp,t₀,d⟩ := s.find T hp m
      have pay := bound r hr t₀
      rw [rp] at pay
      have u : t p < s.shift p-s.h r/1000 := lt_of_not_ge fun l => pay ((v p).filter.down l j)
      linarith only [u,d]
    · linarith only [s.shiftPos _ hp,i,m]
  rw [s.split,←mul_sum,sum_sub_distrib] at est
  linarith only [e,shift,est]

end Toll

abbrev Triad (K : Type) := Pt K × Pt K × Pt K

namespace Triad

def revC {R : Type} [CommRing R] (t : Triad R) : Pt R :=
  (t.1.1+t.2.1.1-t.2.2.1,t.1.2+t.2.1.2-t.2.2.2)

def disc {R : Type} [CommRing R] (x y : Pt R) :=
  (x.1-y.1)*(x.2-y.2)

def pole {R : Type} [CommRing R] (t : Triad R) := disc t.1 t.2.1

def area {R : Type} [CommRing R] (x y z : Pt R) :=
  (x.2-y.2)*(x.1-z.1) - (x.2-z.2)*(x.1-y.1)

/-- The value at the opposite centers of the analytic C3 polynomial,
cleared by six powers per squared chord. -/
def cleared {R : Type} [CommRing R] (a b c : Triad R) :=
  let x := revC a
  let y := revC b
  let z := revC c
  (disc x y * disc x z * disc y z + area x y z * area x y z) *
    (pole a * pole b * pole c)^6

def send {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (p : Triad R) : Triad T :=
  ((f p.1.1,f p.1.2),(f p.2.1.1,f p.2.1.2),(f p.2.2.1,f p.2.2.2))

theorem map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (a b c : Triad R) :
    f (cleared a b c) = cleared (send f a) (send f b) (send f c) := by
  simp only [cleared,send,revC,pole,area,disc,map_mul,map_add,map_pow,map_sub]

theorem lift_ne (ev : A →+* F) {a b c : Triad A}
    (neq : cleared (send ev a) (send ev b) (send ev c) ≠ 0) :
    cleared (send A.subtype a) (send A.subtype b) (send A.subtype c) ≠ 0 := by
  rw [←map]
  exact fun h => neq (by rw [←map,show cleared a b c = 0 from Subtype.ext h,map_zero])

structure Budget (S : Finset P) (v : P → LocalOrder K) (B : ℝ) (a : Triad K) : Prop where
  q : cap S v B a.1
  r : cap S v B a.2.1
  c : cap S v B a.2.2

namespace Budget

variable {x y z : Triad K}

theorem first (a : Budget S v B x) : Toll S v (B+B+B) (revC x).1 :=
  (a.q.left.add a.r.left).sub a.c.left

theorem second (a : Budget S v B x) : Toll S v (B+B+B) (revC x).2 :=
  (a.q.right.add a.r.right).sub a.c.right

theorem base (a : Budget S v B x) : Toll S v (4*B) (pole x) := by
  rw [show 4*B=B+B+(B+B) by ring]
  exact (a.q.left.sub a.r.left).mul (a.q.right.sub a.r.right)

theorem dist (a : Budget S v B x) (b : Budget S v B y) :
    Toll S v (12*B) (disc (revC x) (revC y)) := by
  have h := (a.first.sub b.first).mul (a.second.sub b.second)
  convert h using 1
  · ring
  · rfl

theorem det (a : Budget S v B x) (b : Budget S v B y) (c : Budget S v B z) :
    Toll S v (24*B) (area (revC x) (revC y) (revC z)) := by
  have h := ((a.second.sub b.second).mul (a.first.sub c.first)).sub
    ((a.second.sub c.second).mul (a.first.sub b.first))
  convert h using 1
  · ring
  · rfl

theorem fee (a : Budget S v B x) (b : Budget S v B y) (c : Budget S v B z) :
    Toll S v (156*B) (cleared x y z) := by
  have h := (((a.dist b).mul (a.dist c)).mul (b.dist c)).add ((a.det b c).mul (a.det b c))
  have k := h.mul (((a.base.mul b.base).mul c.base).pow 6)
  convert k using 1
  · ring
  · rfl

end Budget
end Triad
end
end Erdos104C4

#print axioms Erdos104C4.Triad.Budget.fee
