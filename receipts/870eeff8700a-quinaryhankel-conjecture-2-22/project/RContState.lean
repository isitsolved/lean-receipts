import RContBlocks

/-! Neighboring continuants satisfy a bit-dependent invariant modulo four. -/
namespace FiveHan

def DAdj (x y b : ℤ) : Prop :=
  ¬ (x ≡ 0 [ZMOD 4]) ∧ ¬ (y ≡ 0 [ZMOD 4]) ∧
  (b = 0 → ¬ (x ≡ y [ZMOD 4])) ∧
  (b = 1 → ¬ (x+y ≡ 0 [ZMOD 4]))

theorem DAdj.zero_rule {x y : ℤ} (h : DAdj x y 0) :
    DAdj x y 0 ∧ DAdj y x 0 ∧ DAdj x y 0 ∧
    DAdj y (x-y) 1 ∧ DAdj (x-y) y 1 := by
  obtain ⟨hx, hy, hxy, _⟩ := h
  have hs : ¬ (x-y ≡ 0 [ZMOD 4]) := by
    rw [Int.modEq_zero_iff_dvd, ←Int.modEq_iff_dvd]
    exact fun he => hxy rfl he.symm
  have hu : DAdj x y 0 := ⟨hx,hy,hxy,fun he => by contradiction⟩
  refine ⟨hu, ⟨hy,hx,fun _ he => hxy rfl he.symm,fun he => by contradiction⟩, hu,
    ⟨hy,hs,fun he => by contradiction,fun _ => ?_⟩,
    ⟨hs,hy,fun he => by contradiction,fun _ => ?_⟩⟩
  · rw [add_sub_cancel]
    exact hx
  · rw [sub_add_cancel]
    exact hx

theorem DAdj.one_rule {x y : ℤ} (h : DAdj x y 1) :
    DAdj x (y+x) 0 ∧ DAdj (y+x) x 0 ∧ DAdj x y 1 ∧
    DAdj y x 1 ∧ DAdj x y 1 := by
  have hs : ¬ (y+x ≡ 0 [ZMOD 4]) := by rw [add_comm]; exact h.2.2.2 rfl
  have hz : ¬ (x ≡ y+x [ZMOD 4]) := by
    rw [Int.modEq_iff_dvd, add_sub_cancel_right, ←Int.modEq_zero_iff_dvd]
    exact h.2.1
  exact ⟨⟨h.1,hs,fun _ => hz,fun he => by contradiction⟩,
    ⟨hs,h.1,fun _ he => hz he.symm,fun he => by contradiction⟩, h,
    ⟨h.2.1,h.1,fun he => by contradiction,fun _ => hs⟩, h⟩

theorem D_children (n : ℕ) (hn : 1 ≤ n) (h : DAdj (D n) (D (n+1)) (bit n)) :
    DAdj (D (5*n)) (D (5*n+1)) (bit (5*n)) ∧
    DAdj (D (5*n+1)) (D (5*n+2)) (bit (5*n+1)) ∧
    DAdj (D (5*n+2)) (D (5*n+3)) (bit (5*n+2)) ∧
    DAdj (D (5*n+3)) (D (5*n+4)) (bit (5*n+3)) ∧
    DAdj (D (5*n+4)) (D (5*n+5)) (bit (5*n+4)) := by
  rw [show 5*n+5=5*(n+1) by omega, D_five, D_five (n+1), D_five_one n hn,
    D_five_two n hn, D_five_three, D_five_four n hn, bit_five, bit_five_one,
    bit_five_two, bit_five_three, bit_five_four]
  rcases bit_cases n with hb|hb
  · rw [hb] at h ⊢
    simpa only [zero_mul, add_zero, zero_add, neg_one_mul, sub_eq_add_neg] using h.zero_rule
  · rw [hb] at h ⊢
    simpa only [one_mul, sub_self, zero_mul, add_zero] using h.one_rule

theorem D_pair (n : ℕ) (hn : 1 ≤ n) : DAdj (D n) (D (n+1)) (bit n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 5
    · obtain ⟨_, h₁,h₂,h₃,h₄,h₅,_⟩ := D_base
      have b₁ : bit 1 = 0 := bit_five_one 0
      have b₂ : bit 2 = 0 := (bit_five_two 0).trans bit_zero
      have b₃ : bit 3 = 1 := bit_five_three 0
      have b₄ : bit 4 = 1 := bit_five_four 0
      have e : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases e with rfl|rfl|rfl|rfl <;>
        norm_num [DAdj,Int.ModEq,h₁,h₂,h₃,h₄,h₅,b₁,b₂,b₃,b₄]
    let q := n/5
    have hq : 1 ≤ q := by unfold q; omega
    have hlt : q < n := by unfold q; omega
    obtain ⟨r₀,r₁,r₂,r₃,r₄⟩ := D_children q hq (ih q hlt hq)
    have he : n = 5*q ∨ n = 5*q+1 ∨ n = 5*q+2 ∨ n = 5*q+3 ∨ n = 5*q+4 := by
      unfold q
      omega
    rcases he with he | he | he | he | he <;> rw [he]
    · exact r₀
    · exact r₁
    · exact r₂
    · exact r₃
    · exact r₄

theorem D_nonzero (n : ℕ) : ¬ (D n ≡ 0 [ZMOD 4]) := by
  by_cases h : n = 0
  · rw [h,D_empty]
    decide
  exact (D_pair n (by omega)).1

end FiveHan
