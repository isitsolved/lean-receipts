import CapAnchorForms101
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

noncomputable section
namespace CapChar101
open Classical
variable {V U : Type} [AddCommGroup U] [Module ℚ U]
set_option maxHeartbeats 450000

theorem clearList (l : List ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∀ x ∈ l, ∃ t : ℤ, (t : ℚ) = b * x := by
  induction l with
  | nil => exact ⟨1,by decide, by simp⟩
  | cons x l ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨b*x.den, Nat.mul_pos hb x.den_pos, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨↑b*z.num, by rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc,
        Rat.den_mul_eq_num]⟩
    · obtain ⟨k,hk⟩ := h z hz
      refine ⟨k*↑x.den, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hk, mul_right_comm]

theorem intLabels (S : Finset V) (x : V → U) :
    ∃ w : V → ℤ, (∀ a ∈ S, ∀ b ∈ S, w a = w b → x a = x b) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x a + x b = x c → w a + w b = w c := by
  let del := fun ab : V × V => x ab.1 - x ab.2
  obtain ⟨f,hf⟩ := CapAnchorForms101.avoid ℚ ((S ×ˢ S).toList.map del)
  obtain ⟨b,hb,h⟩ := clearList (S.toList.map (fun i => f (x i)))
  have t (i : V) : ∃ z : ℤ, i ∈ S → (z:ℚ) = b * f (x i) := by
    by_cases hi : i ∈ S
    · obtain ⟨z,hz⟩ := h _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi,rfl⟩)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hh => (hi hh).elim⟩
  choose w hw using t
  refine ⟨w, ?_, ?_⟩
  · intro i hi j hj he
    have hz := congrArg (fun z : ℤ => (z : ℚ)) he
    simp only [hw i hi,hw j hj] at hz
    by_contra hne
    apply hf _ (List.mem_map.mpr ⟨(i,j), Finset.mem_toList.mpr
      (Finset.mem_product.mpr ⟨hi,hj⟩),rfl⟩) (sub_ne_zero.mpr hne)
    exact (map_sub f _ _).trans (sub_eq_zero.mpr (mul_left_cancel₀ (by positivity) hz))
  · intro i hi j hj k hk he
    have hz : ((w i + w j : ℤ) : ℚ) = (w k : ℚ) := by
      rw [Int.cast_add, hw i hi, hw j hj, hw k hk, ← mul_add, ← map_add, he]
    exact_mod_cast hz

/-- The finite character family k ↦ k·w has uniform nonzero differences. -/
theorem labels (S : Finset V) (x : V → U) (n : ℕ) :
    ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ ∃ w : V → ZMod p,
    (∀ a ∈ S, ∀ b ∈ S, w a = w b → x a = x b) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x a + x b = x c → w a + w b = w c := by
  obtain ⟨z,inj,had⟩ := intLabels S x
  let d := fun ab : V × V => (z ab.2 - z ab.1).natAbs
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (n + (S ×ˢ S).sup d + 1)
  refine ⟨p, by omega, hq, fun i => ↑(z i), ?_, ?_⟩
  · intro a ha b hb he
    apply inj a ha b hb
    by_contra hn
    have hu := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he) (sub_ne_zero.mpr (Ne.symm hn))
    have hd : d (a,b) ≤ (S ×ˢ S).sup d := Finset.le_sup (Finset.mem_product.mpr ⟨ha,hb⟩)
    change (z b - z a).natAbs ≤ _ at hd
    rw [Int.natAbs_natCast] at hu
    omega
  · intro a ha b hb c hc he
    exact (Int.cast_add _ _).symm.trans (congrArg (fun z : ℤ => (z:ZMod p)) (had _ ha _ hb _ hc he))

end CapChar101

