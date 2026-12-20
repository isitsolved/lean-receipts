import B26.HigherDerivative
import B26.Dimensions

/-!
Choose the largest ratio to Yang's proposed value, allowing every
particle number and cut in one fixed dimension. This lets a proof use
bounds at other cuts without assuming the conjecture there.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k m : ℕ} {x y : State ι} {D : ℝ}

theorem Maximizes.contract_transfer (h : Maximizes p q x y) {v : State ι}
    (hv : Degree k v) (hk : k ≤ p) (hd : Bound ι (p-k) q D) (hn : 0 ≤ D) :
    Fock.sq (wedge x y)^2 * Fock.sq (rightCut v x) ≤
      D * Fock.sq (rightCut v (wedge x y)) := by
  let u := rightCut v x
  have hu : Degree (p-k) u := rightCut_degree hv (by rw [Nat.add_sub_of_le hk]; exact h.dx)
  have hm := hd u y hu h.dy
  rw [h.ny, mul_one] at hm
  have he : ip (wedge u y) (rightCut v (wedge x y)) =
      Fock.sq (wedge x y) * Fock.sq u := by
    have e := h.contract_first v hv
    rw [innerC_self, ← Complex.ofReal_mul] at e
    simpa only [u, innerC, Complex.re_sum, ip, Complex.ofReal_re] using congrArg Complex.re e
  have ht := (ip_sq (wedge u y) (rightCut v (wedge x y))).trans
    (mul_le_mul_of_nonneg_right hm (sq_nn _))
  rw [he] at ht
  rcases (sq_nn u).eq_or_lt with h0|h0
  · change _ * Fock.sq u ≤ _
    rw [← h0, mul_zero]
    exact mul_nonneg hn (sq_nn _)
  apply le_of_mul_le_mul_right _ h0
  change _ * Fock.sq u * _ ≤ _
  linarith only [ht]

def factor (p q r : ℕ) := yang (p/2) (q/2) (r/2)

lemma factor_pos (p q r : ℕ) : 0 < factor p q r := yang_pos ..

def Scaled (ι : Type) [LinearOrder ι] [Fintype ι] (D : ℝ) (p q r : ℕ) : Prop :=
  Bound ι p q (D * factor p q r)

theorem Scaled.mono {E : ℝ} (h : Scaled ι D p q r) (hle : D ≤ E) :
    Scaled ι E p q r := by
  intro x y hx hy
  exact (h x y hx hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (factor_pos ..).le) (sq_nn _)) (sq_nn _))

theorem Scaled.swap (h : Scaled ι D p q r) : Scaled ι D q p r := by
  unfold Scaled factor
  rw [yang_swap]
  exact Bound.swap h

theorem Scaled.cycle (h : Scaled ι D p q r) (hd : Fintype.card ι = p+q+r)
    (hn : 0 ≤ D) : Scaled ι D r p q := by
  unfold Scaled factor
  rw [yang_cycle]
  exact Bound.cycle h (by omega) (mul_nonneg hn (factor_pos ..).le)

def Hard (p q r : ℕ) : Prop :=
  p % 2 = 1 ∧ q % 2 = 1 ∧ r % 2 = 0 ∧ 3 ≤ q ∧ q ≤ p ∧ 5 ≤ p ∧ 4 ≤ r

def Hit (ι : Type) [LinearOrder ι] [Fintype ι] (D : ℝ) : Prop :=
  ∃ p q r, Fintype.card ι = p+q+r ∧ Hard p q r ∧
    ∃ x y : State ι, Maximizes p q x y ∧ Fock.sq (wedge x y) = D * factor p q r

private lemma pick (S : Finset (ℕ × ℕ × ℕ)) :
    ∃ D : ℝ, 1 ≤ D ∧ (D = 1 ∨ Hit ι D) ∧ ∀ p q r, (p,q,r) ∈ S →
      Fintype.card ι = p+q+r → Hard p q r → Scaled ι D p q r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,le_rfl,Or.inl rfl,by simp⟩
  | @insert t S _ ih =>
    obtain ⟨p,q,r⟩ := t
    obtain ⟨D,hD,hcase,hS⟩ := ih
    by_cases h : Fintype.card ι = p+q+r → Hard p q r → Scaled ι D p q r
    · refine ⟨D,hD,hcase,?_⟩
      intro a b c he
      rcases mem_insert.mp he with he|he
      · obtain ⟨rfl,rfl,rfl⟩ := (show a = p ∧ b = q ∧ c = r by simpa using he)
        exact h
      exact hS a b c he
    push Not at h
    obtain ⟨hd,hh,hno⟩ := h
    have fail : ∃ x y : State ι, Maximizes p q x y ∧
        D * factor p q r < Fock.sq (wedge x y) := by
      by_contra! hf
      exact hno (reduce_max (mul_nonneg (by linarith : 0 ≤ D) (factor_pos ..).le)
        fun x y hx hy nx ny _ hm => hf x y ⟨hx,hy,nx,ny,hm⟩)
    obtain ⟨x,y,hm,hlt⟩ := fail
    let E := Fock.sq (wedge x y) / factor p q r
    have hDE : D ≤ E := ((lt_div_iff₀ (factor_pos ..)).mpr hlt).le
    have eq : Fock.sq (wedge x y) = E * factor p q r :=
      (div_mul_cancel₀ _ (factor_pos ..).ne').symm
    refine ⟨E,hD.trans hDE,Or.inr ⟨p,q,r,hd,hh,x,y,hm,eq⟩,?_⟩
    intro a b c he HA HB
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl,rfl⟩ := (show a = p ∧ b = q ∧ c = r by simpa using he)
      rw [Scaled, ← eq]
      exact hm.bound
    exact (hS a b c he HA HB).mono hDE

private lemma even_scaled {a b c : ℕ} (hd : Fintype.card ι = 2*(a+1+b+c)) (hn : 0 ≤ D)
    (h : Scaled ι D (2*a+1) (2*b+1) (2*c)) :
    Scaled ι D (2*(a+1)) (2*b) (2*c) := by
  have e : yang (a+1) b c =
      yang a b c * (((a:ℝ)+b+1)*(a+c+1) / ((a+1)*(a+b+c+1))) := by
    unfold yang
    rw [show a+1+b = a+b+1 by omega,show a+1+c = a+c+1 by omega,
        show a+b+1+c = a+b+c+1 by omega]
    simp only [fac_succ, Nat.cast_add]
    rw [div_mul_div_comm]
    congr 1 <;> ring
  unfold Scaled factor at *
  rw [show (2*a+1)/2 = a by omega, show (2*b+1)/2 = b by omega,
    show 2*c/2 = c by omega] at h
  have T := transfer (p := 2*a+1) (q := 2*b) (by omega : 2*a+1+1+2*b ≤ Fintype.card ι)
    (mul_nonneg hn (yang_pos a b c).le) h
  rw [show 2*a+1+1=2*(a+1) by omega,hd] at T
  rw [show 2*(a+1)/2 = a+1 by omega,show 2*b/2=b by omega,show 2*c/2=c by omega,e]
  rw [← mul_assoc]
  convert T using 2
  push_cast
  field_simp
  ring

def Controls (ι : Type) [LinearOrder ι] [Fintype ι] (D : ℝ) : Prop :=
  ∀ a b c, Fintype.card ι = a+b+c → Scaled ι D a b c

theorem controls_of_hard (he : Fintype.card ι = 2*m) (hn : 1 ≤ D)
    (h : ∀ p q r, Fintype.card ι = p+q+r → Hard p q r → Scaled ι D p q r) :
    Controls ι D := by
  have hD : 0 ≤ D := by linarith
  have low (p q r : ℕ) (hd : Fintype.card ι = p+q+r)
      (hl : p ≤ 2 ∨ q ≤ 2 ∨ r ≤ 2 ∨ p+q ≤ 6 ∨ q+r ≤ 6 ∨ r+p ≤ 6) :
      Scaled ι D p q r := by
    apply Scaled.mono _ hn
    rw [Scaled,one_mul]
    exact triple_known hd he hl
  have ho (p q r : ℕ) (hd : Fintype.card ι = p+q+r) (hp : p % 2 = 1) (hq : q % 2 = 1) :
      Scaled ι D p q r := by
    by_cases hl : p ≤ 2 ∨ q ≤ 2 ∨ r ≤ 2 ∨ p+q ≤ 6 ∨ q+r ≤ 6 ∨ r+p ≤ 6
    · exact low p q r hd hl
    rcases le_total q p with hq'|hp'
    · exact h _ _ _ hd (by unfold Hard; omega)
    · exact (h q p r (by omega) (by unfold Hard; omega)).swap
  intro p q r hd
  by_cases hz : p ≤ 2
  · exact low p q r hd (.inl hz)
  by_cases hp : p % 2 = 1
  · by_cases hq : q % 2 = 1
    · exact ho p q r hd hp hq
    exact (ho r p q (by omega) (by omega) hp).swap.cycle (by omega) hD |>.swap
  by_cases hq : q % 2 = 1
  · exact (ho q r p (by omega) hq (by omega)).cycle (by omega) hD
  have h' := even_scaled (a := p/2-1) (b := q/2) (c := r/2) (ι := ι) (by omega) hD
    (ho _ _ _ (by omega) (by omega) (by omega))
  rwa [show 2*(p/2-1+1) = p by omega, show 2*(q/2) = q by omega,
    show 2*(r/2) = r by omega] at h'

theorem best_ratio (he : Fintype.card ι = 2*m) :
    ∃ D : ℝ, 1 ≤ D ∧ Controls ι D ∧ (D = 1 ∨ Hit ι D) := by
  let A := range (Fintype.card ι + 1)
  obtain ⟨D,hD,hc,hS⟩ := pick (ι := ι) (A ×ˢ A ×ˢ A)
  refine ⟨D,hD,controls_of_hard he hD ?_,hc⟩
  intro a b c hd
  apply hS a b c _ hd
  simp only [A,mem_product,mem_range]
  omega


structure Worst (p q r : ℕ) (x y : State ι) (D : ℝ) : Prop extends Maximizes p q x y where
  dim : Fintype.card ι = p+q+r
  large : 1 < D
  controls : Controls ι D
  sharp : Fock.sq (wedge x y) = D * factor p q r

/-- A necessary condition for every order of contraction. The same ratio
on the two cuts cancels, leaving only explicit factorials. -/
theorem Worst.compare (h : Worst p q r x y D)
    {v : State ι} (hv : Degree k v) (hk : k ≤ p) :
    factor p q r * Fock.sq (wedge x y) * Fock.sq (rightCut v x) ≤
      factor (p-k) q (r+k) * Fock.sq (rightCut v (wedge x y)) := by
  have hd := h.dim
  have ht := h.controls (p-k) q (r+k) (by omega)
  have hD : 0 < D := zero_lt_one.trans h.large
  have hs := h.toMaximizes.contract_transfer hv hk ht
    (mul_nonneg hD.le (factor_pos ..).le)
  apply le_of_mul_le_mul_left _ hD
  rw [← mul_assoc, ← mul_assoc D, ← h.sharp, ← mul_assoc D, ← pow_two]
  exact hs

theorem Worst.flip (h : Worst p q r x y D) : Worst q p r y x D where
  toMaximizes := h.toMaximizes.swap
  dim := by have := h.dim; omega
  large := h.large
  controls := h.controls
  sharp := by rw [h.toMaximizes.swapped_sq, h.sharp, factor, factor, yang_swap]

/-- To prove all upper bounds in the dimension, one may rule out just
the maximizers whose ratio is largest over all cuts. -/
theorem all_of_no_worst {n K : ℕ} (he : Fintype.card ι = 2*m)
    (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ p q r, Hard p q r → ∀ x y : State ι, ∀ D, ¬ Worst p q r x y D) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  obtain ⟨D,hD,hc,ht⟩ := best_ratio he
  rcases hD.eq_or_lt with h1|h1
  · subst D
    apply (triple_iff he hn hk).mpr
    have hs := hc K (2*n-K) (Fintype.card ι - 2*n) (by omega)
    rw [Scaled,one_mul] at hs
    exact hs
  rcases ht with h2|⟨p,q,r,hd,hh,x,y,hm,hf⟩
  · exact False.elim (ne_of_gt h1 h2)
  exact False.elim (H p q r hh x y D ⟨hm,hd,h1,hc,hf⟩)

end
end B26.Color
