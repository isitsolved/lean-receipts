import C4Plane104

/-! Integrate C1 loads over finite weighted depth cells.
The degree bound and the load threshold are uniform in all layer data. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet Erdos104.Sampling UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4

noncomputable section
open scoped Classical

variable {K F X Y : Type} [Field K] [Field F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ}

/-- The coordinate contact threshold is measured in depth units. A bounded
change of gauge is subtracted only once per place. -/
structure Steps (L : Finset I) (w : I → ℝ) (S : Finset P) (B : ℝ) where
  place : I → P
  h : I → ℝ
  shift : P → ℝ
  pos : ∀ i ∈ L, 0 ≤ w i
  here : ∀ i ∈ L, place i ∈ S
  width : ∀ p ∈ S, ∀ r, 0 ≤ r →
    mass L w (fun i => place i = p ∧ h i ≤ r) ≤ r
  loss : ∑ p ∈ S, shift p ≤ B
  shiftPos : ∀ p ∈ S, 0 ≤ shift p

namespace Steps

variable (s : Steps L w S B)

def localMass (T : I → Prop) (p : P) := mass L w (fun i => s.place i = p ∧ T i)

theorem split (T : I → Prop) :
    ∑ p ∈ S, s.localMass T p = mass L w T := by
  unfold localMass mass
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem (s.place i) (s.here i hi)]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]

theorem find (T : I → Prop) {p} (hp : p ∈ S) (pos : 0 < s.localMass T p) :
    ∃ i ∈ L, s.place i = p ∧ T i ∧ s.localMass T p ≤ s.h i := by
  let Q := L.filter fun i => s.place i = p ∧ T i
  have hpos : Q.Nonempty := by
    by_contra ne
    have empty : Q = ∅ := not_nonempty_iff_eq_empty.mp ne
    have eq : s.localMass T p = ∑ i ∈ Q, w i := by
      simp only [localMass,Q,mass,sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    rw [eq,empty,sum_empty] at pos
    exact pos.false
  obtain ⟨i,hi,u⟩ := Q.exists_max_image s.h hpos
  obtain ⟨e,a,b⟩ := mem_filter.mp hi
  refine ⟨i,e,a,b,?_⟩
  have r : s.localMass T p ≤ max (s.h i) 0 := by
    refine (mass_mono s.pos ?_).trans (s.width p hp _ (le_max_right _ _))
    intro j hj c
    exact ⟨c.1,(u j (mem_filter.mpr ⟨hj,c⟩)).trans (le_max_left _ _)⟩
  exact (le_max_iff.mp r).resolve_right pos.not_ge

def touch (v : P → LocalOrder K) (i : I) (x y : Pt K) :=
  fine (v (s.place i)).filter (s.h i / 1000 - s.shift (s.place i)) (x-y)

theorem pursuit_of_mass {R : I → X → Y → Prop} {x : X} {u : Pt K} {z : Y → Pt K}
    (f : ∀ i ∈ L, ∀ y, R i x y → s.touch v i u (z y))
    (E : Finset Y) {r : ℝ} (h : 1000 * (r+B) < load L w R E x) :
    pursuit S v r (fun y : ↥E => z y) u := by
  let T := hit R x E
  let q (p) := s.localMass T p / 1000 - s.shift p
  refine ⟨q,?_,?_⟩
  · dsimp only [q]
    rw [sum_sub_distrib,sum_congr rfl (fun p _ => div_eq_mul_inv (s.localMass T p) (1000:ℝ)),←sum_mul,s.split,←div_eq_mul_inv]
    change 1000 * (r+B) < mass L w T at h
    linarith only [h,s.loss]
  intro p hp
  by_cases a : q p ≤ 0
  · exact Or.inl a
  have t : 0 < s.localMass T p := by
    dsimp only [q] at a
    linarith only [a,s.shiftPos p hp]
  obtain ⟨i,hi,j,⟨y,hy,c⟩,b⟩ := s.find T hp t
  have hq : q p ≤ s.h i / 1000 - s.shift p :=
    by dsimp only [q]; linarith only [b]
  have e := f i hi y c
  unfold touch at e
  rw [j] at e
  exact Or.inr ⟨⟨y,hy⟩,(v p).filter.down hq e.1,(v p).filter.down hq e.2⟩

theorem pair_fee (pr : productBound S v) {x y : Pt K}
    (a : cap S v B x) (b : cap S v B y) (ne : x.1 ≠ y.1)
    {T : I → Prop} (f : ∀ i ∈ L, T i → s.touch v i x y) :
    mass L w T ≤ 3000 * B := by
  have nz : x.1-y.1 ≠ 0 := sub_ne_zero.mpr ne
  have g := pr _ nz (fun p hp => sub_high (a.outside p hp).1 (b.outside p hp).1)
  obtain ⟨r,hr,er⟩ := a.localize
  obtain ⟨t,ht,et⟩ := b.localize
  have atp (p) (hp : p ∈ S) :
      s.localMass T p ≤ 1000 * (((v p).ord (x.1-y.1) : ℝ) + s.shift p - r p - t p) := by
    have r0 := (er p hp).1
    have t0 := (et p hp).1
    by_cases cost : 0 < s.localMass T p
    · obtain ⟨i,hi,j,ti,u⟩ := s.find T hp cost
      have e := f i hi ti
      unfold touch at e
      rw [j] at e
      have h : s.h i / 1000 - s.shift p ≤ ((v p).ord (x.1-y.1) : ℝ) :=
        Or.resolve_left e.1 nz
      linarith only [r0,t0,u,h]
    · have low := sub_high
        ((v p).filter.down (add_le_of_nonpos_right t0) (er p hp).2.1)
        ((v p).filter.down (add_le_of_nonpos_left r0) (et p hp).2.1)
      have h : r p + t p ≤ ((v p).ord (x.1-y.1) : ℝ) := Or.resolve_left low nz
      linarith only [cost,h,s.shiftPos p hp]
  have tot := sum_le_sum atp
  rw [s.split,←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_add_distrib] at tot
  linarith only [tot,hr,ht,s.loss,g]

abbrev Box (d : ℕ) := Fin (2*d)

def Trapped (f : X → Pt F) (d : ℕ) (P : X → Prop) :=
  ∃ G : Pt F → F, Plane (degree (Box d)) G ∧ (∃ z, G z ≠ 0) ∧
    ∀ x, P x → G (f x) = 0

theorem heavy [CharZero F] (pr : productBound S v) (hB : 0 ≤ B) (ev : A →+* F)
    (u : X → Pt A) (z : Y → Pt K)
    (cx : ∀ x, cap S v B (lift (u x))) (cy : ∀ y, cap S v B (z y))
    {R : I → X → Y → Prop} (f : ∀ i ∈ L, ∀ x y, R i x y → s.touch v i (lift (u x)) (z y))
    {d : ℕ} (hd : 0 < d) (E : Finset Y) (small : E.card ≤ d^2) :
    Trapped (fun x => specializeAt ev (u x)) d
      (fun x => d*(10000*B) < load L w R E x) := by
  let W := {x // d*(10000*B) < load L w R E x}
  let g (y : ↥E) := z y
  have enough : 1000 * (2 * (degree (Box d) : ℝ) * B + B) ≤ d*(10000*B) := by
    have a : (degree (Box d) : ℝ) ≤ 4*d := by
      exact_mod_cast (show degree (Box d) ≤ 4*d by
        simp only [degree,Box,Fintype.card_fin]; omega)
    have b : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_right a hB,mul_le_mul_of_nonneg_right b hB,
      mul_nonneg (Nat.cast_nonneg d) hB]
  have h (x : W) : pursuit S v (2 * degree (Box d) * B) g (lift (u x)) :=
    s.pursuit_of_mass (fun i hi y hy => f i hi x y hy) E (enough.trans_lt x.property)
  have few : 2 * Fintype.card ↥E ≤ Fintype.card (Box d) ^ 2 := by
    rw [Fintype.card_coe,Fintype.card_fin,mul_pow]; omega
  obtain ⟨G,a,b,r⟩ := anchor_plane Fin.val Fin.val_injective ev g (fun x : W => u x)
    (by rw [Fintype.card_fin]; omega) few hB pr (fun y => cy y) (fun x => cx x) h
  exact ⟨G,a,b,fun x e => r ⟨x,e⟩⟩

end Steps
end
end Erdos104C4
