import G3Width104

/-! K4–5. Numerical end of the argument on a finite collection of
windows. No independence of roles, countable sum or limit is implicit. -/
namespace Erdos104.K45
open Finset
open scoped Classical

variable {X Y J : Type} {u m e d : ℝ}

structure Valid (m e d u : ℝ) : Prop where
  qm : 0 ≤ m
  dd : 0 ≤ d
  hit : m*u ≤ e
  bill : d ≤ m*u*(1-u)

/-- K3 as equalities of masses. The R tests are for one axis only,
on the full event fixing the Q cell; equality to 'same' is geometric. -/
structure Cells (A : Finset X) (B : Finset Y) (α : X → ℝ) (β : Y → ℝ)
    (q same : X × Y → ℝ) : Prop where
  a : A.Nonempty
  b : B.Nonempty
  pos : ∀ i ∈ A, 0 < α i
  pos' : ∀ j ∈ B, 0 < β j
  cap : ∑ i ∈ A, α i ≤ 1
  cap' : ∑ j ∈ B, β j ≤ 1
  product : ∀ i ∈ A, ∀ j ∈ B, q (i,j) = α i * β j
  left : ∀ i ∈ A, ∀ j ∈ B, same (i,j) = q (i,j)*α i
  right : ∀ i ∈ A, ∀ j ∈ B, same (i,j) = q (i,j)*β j

variable {A : Finset X} {B : Finset Y} {α : X → ℝ} {β : Y → ℝ}
    {q same : X × Y → ℝ}

theorem Cells.equal (h : Cells A B α β q same) (i : X) (hi : i ∈ A) (j : Y) (hj : j ∈ B) :
    α i = β j := by
  have pos : 0 < q (i,j) := (h.product i hi j hj).symm ▸ mul_pos (h.pos i hi) (h.pos' j hj)
  exact mul_left_cancel₀ pos.ne' ((h.left i hi j hj).symm.trans (h.right i hi j hj))

theorem Cells.uniform (h : Cells A B α β q same) :
    ∃ u : ℝ, 0 < u ∧ (∀ i ∈ A, α i = u) ∧ (∀ j ∈ B, β j = u) ∧
      A.card*u ≤ 1 ∧ B.card*u ≤ 1 := by
  obtain ⟨i,hi⟩ := h.a
  obtain ⟨j,hj⟩ := h.b
  have a : ∀ k ∈ A, α k = α i :=
    fun k hk => (h.equal k hk j hj).trans (h.equal i hi j hj).symm
  have b : ∀ l ∈ B, β l = α i := fun l hl => (h.equal i hi l hl).symm
  refine ⟨_,h.pos i hi,a,b,?_,?_⟩
  · have c := (sum_congr (s₁:=A) rfl a).symm.trans_le h.cap
    simpa only [sum_const,nsmul_eq_mul] using c
  · have c := (sum_congr (s₁:=B) rfl b).symm.trans_le h.cap'
    simpa only [sum_const,nsmul_eq_mul] using c

theorem Cells.account (h : Cells A B α β q same)
    (a : ∀ i ∈ A, α i = u) (b : ∀ j ∈ B, β j = u) :
    (∑ z ∈ A ×ˢ B, q z) = (A.card:ℝ)*B.card*u^2 ∧
    (∑ z ∈ A ×ˢ B, same z) = (∑ z ∈ A ×ˢ B, q z)*u := by
  constructor
  · have g (z : X × Y) (hz : z ∈ A ×ˢ B) : q z = u^2 := by
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      rw [show q z = α z.1 * β z.2 from h.product _ hi _ hj,a _ hi,b _ hj,sq]
    rw [sum_congr rfl g,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  · rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact (h.left _ hi _ hj).trans (by rw [a _ hi])

/-- Both endpoint projections on the active-state list are injective
by the separate geometric uniqueness argument. The demand bound sees
only the first axis of R, and is unconditional on being a diameter. -/
structure Pairs (S : Finset J) (p : J → X × X) (r : J → Y × Y)
    (A : Finset X) (B : Finset Y) (α : X → ℝ) (q : X × Y → ℝ) (D : J → ℝ) : Prop where
  left : Set.MapsTo p S A.offDiag
  right : Set.MapsTo r S B.offDiag
  one : Set.InjOn p S
  one' : Set.InjOn r S
  nn : ∀ i ∈ S, 0 ≤ D i
  price : ∀ i ∈ S, D i ≤ q ((p i).1,(r i).1) * α (p i).2

theorem off {S : Finset J} {p : J → X × X} (toA : Set.MapsTo p S A.offDiag)
    (inj : Set.InjOn p S) : (S.card:ℝ) ≤ (A.card:ℝ)*(A.card:ℝ)-A.card := by
  have g := card_le_card_of_injOn p toA inj
  rw [offDiag_card] at g
  have n : A.card ≤ A.card * A.card := by
    rcases Nat.eq_zero_or_pos A.card with h|h
    · simp [h]
    exact Nat.le_mul_of_pos_right _ h
  rw [← Nat.cast_mul,← Nat.cast_sub n]
  exact Nat.cast_le.mpr g

private theorem budget {k l n : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (small : k ≤ l) (large : l*u ≤ 1) (h : n ≤ k*k-k) :
    n*u^3 ≤ (k*l*u^2)*u*(1-u) := by
  have g : k*k-k ≤ k*l*(1-u) := by
    linarith only [mul_le_mul_of_nonneg_left small hk,mul_le_mul_of_nonneg_left large hk]
  exact (mul_le_mul_of_nonneg_right (h.trans g) (pow_nonneg hu 3)).trans_eq (by ring)

variable {S : Finset J} {p : J → X × X} {r : J → Y × Y} {D : J → ℝ}

theorem window (h : Cells A B α β q same) (g : Pairs S p r A B α q D) :
    ∃ u : ℝ, 0 < u ∧ Valid (∑ z ∈ A ×ˢ B, q z) (∑ z ∈ A ×ˢ B, same z) (∑ i ∈ S, D i) u := by
  obtain ⟨u,hu,a,b,k,l⟩ := h.uniform
  obtain ⟨m,e⟩ := h.account a b
  have cap : ∑ i ∈ S, D i ≤ (S.card:ℝ)*u^3 := by
    calc
      _ ≤ ∑ _i ∈ S, u^3 := by
        apply sum_le_sum
        intro i hi
        have x := mem_offDiag.mp (g.left hi)
        have y := mem_offDiag.mp (g.right hi)
        apply (g.price i hi).trans_eq
        rw [h.product _ x.1 _ y.1,a _ x.1,a _ x.2.1,b _ y.1]
        ring
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  refine ⟨u,hu,⟨by rw [m]; positivity,sum_nonneg g.nn,e.symm.le,?_⟩⟩
  rw [m]
  apply cap.trans
  rcases le_total (A.card:ℝ) B.card with t|t
  · exact budget (by positivity) hu.le t l (off g.left g.one)
  · rw [mul_comm (A.card:ℝ)]
    exact budget (by positivity) hu.le t k (off g.right g.one')

/-- Weighted square completion at an arbitrary global reference x.
This avoids a separate countable Cauchy–Schwarz inequality. -/
theorem Valid.tangent (h : Valid m e d u) {x : ℝ} (hx : 0 ≤ x) :
    (1+2*x)*d ≤ e + m*x^2 := by
  have b : d ≤ m*u := by linarith only [h.bill,mul_nonneg h.qm (sq_nonneg u)]
  linarith only [h.hit,h.bill,mul_le_mul_of_nonneg_left b hx,mul_nonneg h.qm (sq_nonneg (u-x))]

theorem finite (S : Finset J) (m e d u : J → ℝ)
    (h : ∀ i ∈ S, Valid (m i) (e i) (d i) (u i))
    (total : ∑ i ∈ S, m i ≤ 1) {E : ℝ} (hits : ∑ i ∈ S, e i ≤ E) {x : ℝ} (hx : 0 ≤ x) :
    (1+2*x)*(∑ i ∈ S, d i) ≤ E+x^2 := by
  rw [mul_sum]
  apply (sum_le_sum fun i hi => (h i hi).tangent hx).trans
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add hits (mul_le_of_le_one_left (sq_nonneg _) total)

theorem finite_gap (S : Finset J) (m e d u : J → ℝ)
    (h : ∀ i ∈ S, Valid (m i) (e i) (d i) (u i))
    (total : ∑ i ∈ S, m i ≤ 1) {E : ℝ} (hits : ∑ i ∈ S, e i ≤ E) :
    (∑ i ∈ S, d i) + (∑ i ∈ S, d i)^2 ≤ E := by
  have nn := sum_nonneg (s:=S) fun i hi => (h i hi).dd
  linarith only [finite S m e d u h total hits nn]

/-- The windows need only approximate the diameter mass from below.
The charge bounds are required on these same finite selections. -/
theorem nonlinear {D E : ℝ} (hd : 0 ≤ D)
    (approx : ∀ η : ℝ, 0 < η → ∃ (J : Type) (S : Finset J) (m e d u : J → ℝ),
      (∀ i ∈ S, Valid (m i) (e i) (d i) (u i)) ∧ (∑ i ∈ S, m i ≤ 1) ∧
      (∑ i ∈ S, e i ≤ E) ∧ D < (∑ i ∈ S, d i) + η) :
    D + D^2 ≤ E := by
  by_contra! g
  have p : 0 < 1+2*D := by positivity
  let η := (D + D^2-E)/(1+2*D)
  obtain ⟨J,S,m,e,d,u,h,t,c,a⟩ := approx η (div_pos (sub_pos.mpr g) p)
  have eq : η * (1+2*D) = D+D^2-E := div_mul_cancel₀ _ p.ne'
  linarith only [eq,mul_lt_mul_of_pos_right a p,finite S m e d u h t c hd]

end Erdos104.K45
#print axioms Erdos104.K45.window
#print axioms Erdos104.K45.nonlinear
