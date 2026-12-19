import N18.Triple.Test
import N18.Triple.Rows

/-! # Scale the actual cost and pair opposite longitudes -/
namespace N18.Triple
open Radial Quadrature Coupled MeasureTheory Finset
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

theorem scaled_price (p : ℝ) (u : Direction) (v b : R3) (x : E)
    {L z T : ℝ} (hL : lengthMass x = L) (hZ : |charge pole x| = L*z)
    (hz : 0 ≤ z) (hT : amp p u x = L*T) :
    price p u v b x = L*(Coupled.part (bias p*z) (north (bias p) v b z) T +
      Coupled.part (bias p*z) (south (bias p) v z) T) := by
  have hl := (length_nonneg x).trans hL.le
  have he : remainder p u x = max |L*T| (L*(bias p*z)) - L*(bias p*z) := by
    rw [remainder,hT,hZ,show bias p*(L*z) = L*(bias p*z) by ring]
    simp only [max_def]
    split_ifs <;> linarith
  rw [mul_add,← part_scale hl,← part_scale hl,price,add_comm]
  simp only [lower,upper,topFee,he,lift,hL,hZ,Q,N,S,vector_scale _ hl hz,dotProduct_add,
    dotProduct_sub,dot_const,dotProduct_smul,smul_eq_mul,Coupled.part,north,south]
  congr 2 <;> ring

def paid (p : ℝ) (u : Direction) (v b : R3) (x : E) :=
  price p u v b x + price p u v b (flipPole x)

def sweep (p : ℝ) (u : Direction) (v b : R3) (n : ℕ) (x : E) :=
  ∑ i ∈ range (n+n), paid p u v b (turn (i*(2*step n)) x)

theorem paid_int (p : ℝ) (u : Direction) (v b : R3) : Integrable (paid p u v b) :=
  (price_int p u v b).add
    (flipPole.measurePreserving.integrable_comp_of_integrable (price_int _ _ _ _))

theorem sweep_int (p : ℝ) (u : Direction) (v b : R3) (n : ℕ) :
    Integrable (sweep p u v b n) :=
  integrable_finsetSum _ (fun i _ => (turn ((i:ℝ)*(2*step n))).measurePreserving.integrable_comp_of_integrable
    (paid_int p u v b))

theorem sweep_mean (p : ℝ) (u : Direction) (v b : R3) (n : ℕ) :
    ∫ x, sweep p u v b n x = 4*n * ∫ x, price p u v b x := by
  have hi (t) : Integrable (fun x => paid p u v b (turn t x)) :=
    (turn t).measurePreserving.integrable_comp_of_integrable (paid_int _ _ _ _)
  have hi' : Integrable (fun x => price p u v b (flipPole x)) :=
    flipPole.measurePreserving.integrable_comp_of_integrable (price_int _ _ _ _)
  unfold sweep
  rw [integral_finsetSum _ (fun i _ => hi _)]
  simp only [change_var _ (paid p u v b),sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
  unfold paid
  rw [integral_add (price_int p u v b) hi',change_var]
  ring

theorem paid_turn (p : ℝ) (u : Direction) (v b : R3) (x : E) (h y t w : ℝ)
    (hy : flatten u (turn w x) = lengthMass x*h*y*Real.cos (t+w)) :
    paid p u v b (turn w x) = lengthMass x *
      both (bias p) v b |height x| (|u.z| * |height x|) (scale p*h*y*Real.cos (t+w)) := by
  let L := lengthMass x
  let X := -u.z * height x
  let Y := scale p*h*y*Real.cos (t+w)
  have hl : lengthMass (turn w x) = L := by
    simp only [L,lengthMass,radial,LinearIsometryEquiv.norm_map]
  have hl' : lengthMass (flipPole (turn w x)) = L := by
    simp only [L,lengthMass,radial,LinearIsometryEquiv.norm_map]
  have hq (d : Direction) : charge d (flipPole (turn w x)) =
      2*charge pole (turn w x)*dot d pole-charge d (turn w x) := by
    unfold flipPole
    simp only [charge,reflect_lin,radial,LinearIsometryEquiv.norm_map]
    ring
  have hz : charge pole (flipPole (turn w x)) = charge pole (turn w x) := by
    rw [hq,show dot pole pole = 1 by norm_num [dot,pole]]
    ring
  have ht : flatten u (flipPole (turn w x)) = -flatten u (turn w x) := by
    simp [flatten,hq,dot,first,second,pole]
    ring
  have hz₁ : |charge pole (turn w x)| = L * |height x| := by
    rw [turn_pole,abs_neg,pole_eq,abs_mul,abs_of_nonneg (length_nonneg _)]
  have h₁ : amp p u (turn w x) = L*(X+Y) := by
    change scale p * flatten u (turn w x) + u.z*charge pole (turn w x) = _
    rw [turn_pole,pole_eq,hy]
    unfold X Y L
    ring
  have h₂ : amp p u (flipPole (turn w x)) = L*(X-Y) := by
    change scale p * flatten u (flipPole (turn w x)) + u.z*charge pole (flipPole (turn w x)) = _
    rw [ht,hz,turn_pole,pole_eq,hy]
    unfold X Y L
    ring
  have he : |X| = |u.z| * |height x| := by rw [show X = -u.z * height x by rfl,abs_mul,abs_neg]
  have ha : both (bias p) v b |height x| (|u.z| * |height x|) Y =
      both (bias p) v b |height x| X Y := by
    rw [← he]
    rcases le_total 0 X with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,both_even_left]
  rw [paid,scaled_price p u v b _ hl hz₁ (abs_nonneg _) h₁,
    scaled_price p u v b _ hl' (by rw [hz,hz₁]) (abs_nonneg (height x)) h₂,ha]
  change _ = L*both (bias p) v b |height x| X Y
  unfold both pairPart
  ring

#print axioms paid_turn
end
end N18.Triple


