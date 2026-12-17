import HighPairCore
import FourShape
import LowProfiles
import Symmetry
import TwoPairRule
open Finset
namespace H17Proof

/-- Fast 3+1+1+1 checker for arbitrary anchor `x` and 3 singletons `y z w`. -/
def fastTriple (x y z w : Class) : Bool :=
  let r := 2 * x.val + 1
  let xs0 := if 3 * r < 128 then [0, r, 2 * r, 3 * r] else [0, 3 * r - 128, r, 2 * r]
  (runSteps [2*y.val+1, 2*z.val+1, 2*w.val+1] xs0).isSome

/-- Fast 2+2+1+1 checker for anchor pair `x, y` and 2 singletons `z, w`. -/
def fastTwoPair (x y z w : Class) : Bool :=
  let rx := 2 * x.val + 1
  let ry := 2 * y.val + 1
  let xs0 := [0, rx, 2 * rx]
  match mergeNodup 129 xs0 (shiftSorted ry xs0) with
  | none => false
  | some xs1 =>
    match mergeNodup 129 xs1 (shiftSorted (2 * ry) xs0) with
    | none => false
    | some xs2 => (runSteps [2*z.val+1, 2*w.val+1] xs2).isSome

/-- Fast 4+1+1 checker using `pass411`. -/
def fastFour (x y z : Class) : Bool :=
  pass411 (2*x.val+1) (2*y.val+1) (2*z.val+1)

theorem fastTriple_sound (x y z w : Class) (ok : fastTriple x y z w = true) :
    Sufficient (asInt ![2*x.val+1, 2*x.val+1, 2*x.val+1, 2*y.val+1, 2*z.val+1, 2*w.val+1])
      ![2, 1, 0, 0, 0, 0] := by
  unfold fastTriple at ok
  set r := 2 * x.val + 1
  set xs0 := if 3 * r < 128 then [0, r, 2 * r, 3 * r] else [0, 3 * r - 128, r, 2 * r] with hxs0
  change (runSteps [2*y.val+1, 2*z.val+1, 2*w.val+1] xs0).isSome = true at ok
  cases hr : runSteps [2*y.val+1, 2*z.val+1, 2*w.val+1] xs0 with
  | none => rw [hr] at ok; simp at ok
  | some ys =>
    have hsort : xs0.Pairwise (· < ·) := by
      rw [hxs0]; split <;> simp <;> omega
    have hlt0 : ∀ a ∈ xs0, a < 128 := by
      intro a ha
      rw [hxs0] at ha
      by_cases h3 : 3 * r < 128
      · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h|h|h|h <;> omega
      · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h|h|h|h <;> omega
    have hmem_k : ∀ k : ℕ, k ≤ 3 → (k * r) % 128 ∈ xs0 := by
      intro k hk
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      dsimp [xs0]
      split
      · rcases hkc with rfl|rfl|rfl|rfl
        · simp
        · simp [Nat.mod_eq_of_lt (show r < 128 by omega)]
        · simp [Nat.mod_eq_of_lt (show 2 * r < 128 by omega)]
        · simp [Nat.mod_eq_of_lt (show 3 * r < 128 by omega)]
      · rcases hkc with rfl|rfl|rfl|rfl
        · simp
        · simp [Nat.mod_eq_of_lt (show r < 128 by omega)]
        · simp [Nat.mod_eq_of_lt (show 2 * r < 128 by omega)]
        · have e : (3 * r) % 128 = 3 * r - 128 := by omega
          simp [e]
    have hrl : ∀ t ∈ [2*y.val+1, 2*z.val+1, 2*w.val+1], t < 128 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> omega
    apply tripleRule (2*x.val+1) (2*y.val+1) (2*z.val+1) (2*w.val+1)
    unfold pass3111
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
    intro k hk a ha b hb c hc
    have hk' := List.mem_range.mp hk
    have ha' : a ≤ 2 := by simp [digits] at ha; omega
    have hb' : b ≤ 2 := by simp [digits] at hb; omega
    have hc' : c ≤ 2 := by simp [digits] at hc; omega
    by_cases he : (k * r + a * (2*y.val+1) + b * (2*z.val+1) + c * (2*w.val+1)) % 128 =
        (3 * r + (2*y.val+1) + (2*z.val+1) + (2*w.val+1)) % 128
    · right
      let k1 : ℕ := if k ≥ 3 then k - 3 else 0
      let k2 : ℕ := if k ≥ 3 then 0 else 3 - k
      have hk1 : (k1 * r) % 128 ∈ xs0 := hmem_k k1 (by dsimp [k1]; split <;> omega)
      have hk2 : (k2 * r) % 128 ∈ xs0 := hmem_k k2 (by dsimp [k2]; split <;> omega)
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      let cs : List ℤ := [(a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1]
      have hbd : ∀ t ∈ cs, -1 ≤ t ∧ t ≤ 1 := by
        intro t ht
        simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl|rfl|rfl <;> omega
      have heq' : ((((k1 * r) % 128 : ℕ) : ℤ) - (((k2 * r) % 128 : ℕ) : ℤ) +
          dotList cs [2*y.val+1, 2*z.val+1, 2*w.val+1]) % 128 = 0 := by
        have hcast : ((k * r + a * (2*y.val+1) + b * (2*z.val+1) + c * (2*w.val+1) : ℕ) : ℤ) % 128 =
            ((3 * r + (2*y.val+1) + (2*z.val+1) + (2*w.val+1) : ℕ) : ℤ) % 128 := by
          exact_mod_cast he
        have hk12 : (((k1 * r : ℕ) : ℤ) - ((k2 * r : ℕ) : ℤ)) = ((k : ℤ) - 3) * (r : ℤ) := by
          rcases hkc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [k1, k2]
        have hm1 : ((((k1 * r) % 128 : ℕ) : ℤ)) % 128 = ((k1 * r : ℕ) : ℤ) % 128 := by
          push_cast; exact Int.emod_emod _ _
        have hm2 : ((((k2 * r) % 128 : ℕ) : ℤ)) % 128 = ((k2 * r : ℕ) : ℤ) % 128 := by
          push_cast; exact Int.emod_emod _ _
        simp only [cs, dotList, add_zero]
        push_cast at hcast ⊢
        have hlin : ((k : ℤ) - 3) * r + (((a : ℤ) - 1) * (2*y.val+1) + (((b : ℤ) - 1) * (2*z.val+1) +
            ((c : ℤ) - 1) * (2*w.val+1))) =
            ((k : ℤ) * r + a * (2*y.val+1) + b * (2*z.val+1) + c * (2*w.val+1)) -
            (3 * r + (2*y.val+1) + (2*z.val+1) + (2*w.val+1)) := by ring
        omega
      obtain ⟨ek, hz⟩ := runSteps_sound _ xs0 ys hrl hsort hlt0 hr _ _ hk1 hk2 cs rfl hbd heq'
      have ha0 : (a : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hb0 : (b : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hc0 : (c : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hk0 : k = 3 := by
        rcases hkc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [k1, k2] at ek <;> omega
      exact ⟨⟨⟨hk0, by omega⟩, by omega⟩, by omega⟩
    · exact Or.inl he

theorem fastTwoPair_sound (x y z w : Class) (ok : fastTwoPair x y z w = true) :
    Sufficient (asInt ![2*x.val+1, 2*x.val+1, 2*y.val+1, 2*y.val+1, 2*z.val+1, 2*w.val+1])
      ![2, 1, 1, 0, 0, 0] := by
  unfold fastTwoPair at ok
  set rx := 2 * x.val + 1
  set ry := 2 * y.val + 1
  set xs0 : List ℕ := [0, rx, 2 * rx]
  change (match mergeNodup 129 xs0 (shiftSorted ry xs0) with
    | none => false
    | some xs1 =>
      match mergeNodup 129 xs1 (shiftSorted (2 * ry) xs0) with
      | none => false
      | some xs2 => (runSteps [2*z.val+1, 2*w.val+1] xs2).isSome) = true at ok
  cases hm1 : mergeNodup 129 xs0 (shiftSorted ry xs0) with
  | none => rw [hm1] at ok; simp at ok
  | some xs1 =>
    rw [hm1] at ok; dsimp only at ok
    cases hm2 : mergeNodup 129 xs1 (shiftSorted (2 * ry) xs0) with
    | none => rw [hm2] at ok; simp at ok
    | some xs2 =>
      rw [hm2] at ok; dsimp only at ok
      cases hr : runSteps [2*z.val+1, 2*w.val+1] xs2 with
      | none => rw [hr] at ok; simp at ok
      | some ys =>
        have hsort0 : xs0.Pairwise (· < ·) := by simp [xs0, rx]
        have hlt0 : ∀ t ∈ xs0, t < 128 := by
          intro t ht; simp only [xs0, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl|rfl|rfl <;> omega
        obtain ⟨hs_r1, hlt_r1, hmem_r1⟩ := shiftSorted_spec (show ry < 128 by omega) hsort0 hlt0
        obtain ⟨hsort1, hmem1, hdisj1⟩ := mergeNodup_spec hsort0 hs_r1 hm1
        have hlt1 : ∀ t ∈ xs1, t < 128 := by
          intro t ht; rcases (hmem1 t).mp ht with h | h
          · exact hlt0 t h
          · exact hlt_r1 t h
        obtain ⟨hs_r2, hlt_r2, hmem_r2⟩ := shiftSorted_spec (show 2 * ry < 128 by omega) hsort0 hlt0
        obtain ⟨hsort2, hmem2, hdisj2⟩ := mergeNodup_spec hsort1 hs_r2 hm2
        have hlt2 : ∀ t ∈ xs2, t < 128 := by
          intro t ht; rcases (hmem2 t).mp ht with h | h
          · exact hlt1 t h
          · exact hlt_r2 t h
        have hmem_ab : ∀ a b : ℕ, a ≤ 2 → b ≤ 2 → (a * rx + b * ry) % 128 ∈ xs2 := by
          intro a b ha hb
          have hax : a * rx ∈ xs0 := by
            have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
            rcases this with rfl|rfl|rfl <;> simp [xs0]
          have hbc : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases hbc with rfl|rfl|rfl
          · have e : (a * rx + 0 * ry) % 128 = a * rx := by
              rw [zero_mul, add_zero]; exact Nat.mod_eq_of_lt (hlt0 _ hax)
            rw [e]; exact (hmem2 _).mpr (Or.inl ((hmem1 _).mpr (Or.inl hax)))
          · rw [one_mul]
            exact (hmem2 _).mpr (Or.inl ((hmem1 _).mpr (Or.inr ((hmem_r1 _).mpr ⟨a * rx, hax, rfl⟩))))
          · exact (hmem2 _).mpr (Or.inr ((hmem_r2 _).mpr ⟨a * rx, hax, rfl⟩))
        have hinj_ab : ∀ a1 b1 a2 b2 : ℕ, a1 ≤ 2 → b1 ≤ 2 → a2 ≤ 2 → b2 ≤ 2 →
            (a1 * rx + b1 * ry) % 128 = (a2 * rx + b2 * ry) % 128 → a1 = a2 ∧ b1 = b2 := by
          intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 eq
          have ha1x : a1 * rx ∈ xs0 := by
            have : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
            rcases this with rfl|rfl|rfl <;> simp [xs0]
          have ha2x : a2 * rx ∈ xs0 := by
            have : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 := by omega
            rcases this with rfl|rfl|rfl <;> simp [xs0]
          have hmem_b : ∀ a b, a * rx ∈ xs0 → b ≤ 2 →
              (b = 0 → (a * rx + b * ry) % 128 ∈ xs0) ∧
              (b = 1 → (a * rx + b * ry) % 128 ∈ shiftSorted ry xs0) ∧
              (b = 2 → (a * rx + b * ry) % 128 ∈ shiftSorted (2 * ry) xs0) := by
            intro a b hax _
            refine ⟨fun hb0 => ?_, fun hb1 => ?_, fun hb2 => ?_⟩
            · subst hb0; simpa [Nat.mod_eq_of_lt (hlt0 _ hax)] using hax
            · subst hb1; rw [one_mul]; exact (hmem_r1 _).mpr ⟨a * rx, hax, rfl⟩
            · subst hb2; exact (hmem_r2 _).mpr ⟨a * rx, hax, rfl⟩
          have hb_eq : b1 = b2 := by
            have hc1 : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 := by omega
            have hc2 : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 := by omega
            rcases hc1 with rfl|rfl|rfl <;> rcases hc2 with rfl|rfl|rfl
            · rfl
            · exact (hdisj1 _ ((hmem_b a1 0 ha1x (by omega)).1 rfl)
                (eq ▸ (hmem_b a2 1 ha2x (by omega)).2.1 rfl)).elim
            · exact (hdisj2 _ ((hmem1 _).mpr (Or.inl ((hmem_b a1 0 ha1x (by omega)).1 rfl)))
                (eq ▸ (hmem_b a2 2 ha2x (by omega)).2.2 rfl)).elim
            · exact (hdisj1 _ ((hmem_b a2 0 ha2x (by omega)).1 rfl)
                (eq.symm ▸ (hmem_b a1 1 ha1x (by omega)).2.1 rfl)).elim
            · rfl
            · exact (hdisj2 _ ((hmem1 _).mpr (Or.inr ((hmem_b a1 1 ha1x (by omega)).2.1 rfl)))
                (eq ▸ (hmem_b a2 2 ha2x (by omega)).2.2 rfl)).elim
            · exact (hdisj2 _ ((hmem1 _).mpr (Or.inl ((hmem_b a2 0 ha2x (by omega)).1 rfl)))
                (eq.symm ▸ (hmem_b a1 2 ha1x (by omega)).2.2 rfl)).elim
            · exact (hdisj2 _ ((hmem1 _).mpr (Or.inr ((hmem_b a2 1 ha2x (by omega)).2.1 rfl)))
                (eq.symm ▸ (hmem_b a1 2 ha1x (by omega)).2.2 rfl)).elim
            · rfl
          subst hb_eq
          have h1 := hlt0 _ ha1x
          have h2 := hlt0 _ ha2x
          have ha12 : a1 * rx = a2 * rx := by omega
          exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) ha12, rfl⟩
        have hrl : ∀ t ∈ [2*z.val+1, 2*w.val+1], t < 128 := by
          intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl|rfl <;> omega
        apply twoPairRule (2*x.val+1) (2*y.val+1) (2*z.val+1) (2*w.val+1)
        unfold pass2211
        simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
        intro a ha b hb c hc d hd
        have ha' := List.mem_range.mp ha
        have hb' := List.mem_range.mp hb
        have hc' : c ≤ 2 := by simp [digits] at hc; omega
        have hd' : d ≤ 2 := by simp [digits] at hd; omega
        by_cases he : (a * rx + b * ry + c * (2*z.val+1) + d * (2*w.val+1)) % 128 =
            (2 * rx + 2 * ry + (2*z.val+1) + (2*w.val+1)) % 128
        · right
          let a1 : ℕ := if a ≥ 2 then a - 2 else 0
          let a2 : ℕ := if a ≥ 2 then 0 else 2 - a
          let b1 : ℕ := if b ≥ 2 then b - 2 else 0
          let b2 : ℕ := if b ≥ 2 then 0 else 2 - b
          have hac : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
          have hbc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
          have hab1 : (a1 * rx + b1 * ry) % 128 ∈ xs2 := hmem_ab a1 b1 (by dsimp [a1]; split <;> omega) (by dsimp [b1]; split <;> omega)
          have hab2 : (a2 * rx + b2 * ry) % 128 ∈ xs2 := hmem_ab a2 b2 (by dsimp [a2]; split <;> omega) (by dsimp [b2]; split <;> omega)
          let cs : List ℤ := [(c : ℤ) - 1, (d : ℤ) - 1]
          have hbd : ∀ t ∈ cs, -1 ≤ t ∧ t ≤ 1 := by
            intro t ht; simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl|rfl <;> omega
          have heq' : ((((a1 * rx + b1 * ry) % 128 : ℕ) : ℤ) - (((a2 * rx + b2 * ry) % 128 : ℕ) : ℤ) +
              dotList cs [2*z.val+1, 2*w.val+1]) % 128 = 0 := by
            have hcast : ((a * rx + b * ry + c * (2*z.val+1) + d * (2*w.val+1) : ℕ) : ℤ) % 128 =
                ((2 * rx + 2 * ry + (2*z.val+1) + (2*w.val+1) : ℕ) : ℤ) % 128 := by
              exact_mod_cast he
            have ha12 : ((a1 * rx : ℕ) : ℤ) - ((a2 * rx : ℕ) : ℤ) = ((a : ℤ) - 2) * rx := by
              rcases hac with rfl|rfl|rfl|rfl|rfl <;> simp [a1, a2]
            have hb12 : ((b1 * ry : ℕ) : ℤ) - ((b2 * ry : ℕ) : ℤ) = ((b : ℤ) - 2) * ry := by
              rcases hbc with rfl|rfl|rfl|rfl|rfl <;> simp [b1, b2]
            have hm1' : ((((a1 * rx + b1 * ry) % 128 : ℕ) : ℤ)) % 128 = ((a1 * rx + b1 * ry : ℕ) : ℤ) % 128 := by
              push_cast; exact Int.emod_emod _ _
            have hm2' : ((((a2 * rx + b2 * ry) % 128 : ℕ) : ℤ)) % 128 = ((a2 * rx + b2 * ry : ℕ) : ℤ) % 128 := by
              push_cast; exact Int.emod_emod _ _
            simp only [cs, dotList, add_zero]
            push_cast at hcast hm1' hm2' ⊢
            have hlin : (((a : ℤ) - 2) * rx + ((b : ℤ) - 2) * ry) +
                (((c : ℤ) - 1) * (2*z.val+1) + ((d : ℤ) - 1) * (2*w.val+1)) =
                ((a : ℤ) * rx + b * ry + c * (2*z.val+1) + d * (2*w.val+1)) -
                (2 * rx + 2 * ry + (2*z.val+1) + (2*w.val+1)) := by ring
            omega
          obtain ⟨eab, hz⟩ := runSteps_sound _ xs2 ys hrl hsort2 hlt2 hr _ _ hab1 hab2 cs rfl hbd heq'
          obtain ⟨ea12, eb12⟩ := hinj_ab a1 b1 a2 b2
            (by dsimp [a1]; split <;> omega) (by dsimp [b1]; split <;> omega)
            (by dsimp [a2]; split <;> omega) (by dsimp [b2]; split <;> omega) eab
          have hc0 : (c : ℤ) - 1 = 0 := hz _ (by simp [cs])
          have hd0 : (d : ℤ) - 1 = 0 := hz _ (by simp [cs])
          have ha0 : a = 2 := by dsimp [a1, a2] at ea12; split at ea12 <;> omega
          have hb0 : b = 2 := by dsimp [b1, b2] at eb12; split at eb12 <;> omega
          exact ⟨⟨⟨ha0, hb0⟩, by omega⟩, by omega⟩
        · exact Or.inl he

lemma applyTripleFast {A : Finset ℕ} {u : ℤ} {x y z w : Class}
    (hx : 3 ≤ multiplicity A u x) (hy : 0 < multiplicity A u y)
    (hz : 0 < multiplicity A u z) (hw : 0 < multiplicity A u w)
    (ok : fastTriple x y z w = true) : Goal A := by
  apply fastTriple_sound x y z w ok A u
  intro i; fin_cases i
  · exact hx
  · change 1 < multiplicity A u x; omega
  · change 0 < multiplicity A u x; omega
  · exact hy
  · exact hz
  · exact hw

lemma applyTwoPairFast {A : Finset ℕ} {u : ℤ} {x y z w : Class}
    (hx : 3 ≤ multiplicity A u x) (hy : 2 ≤ multiplicity A u y)
    (hz : 0 < multiplicity A u z) (hw : 0 < multiplicity A u w)
    (ok : fastTwoPair x y z w = true) : Goal A := by
  apply fastTwoPair_sound x y z w ok A u
  intro i; fin_cases i
  · exact hx
  · change 1 < multiplicity A u x; omega
  · exact hy
  · change 0 < multiplicity A u y; omega
  · exact hz
  · exact hw

lemma applyFourFast {A : Finset ℕ} {u : ℤ} {x y z : Class}
    (hx : 5 ≤ multiplicity A u x) (hy : 0 < multiplicity A u y)
    (hz : 0 < multiplicity A u z)
    (ok : fastFour x y z = true) : Goal A := by
  apply fourOK_sound (2*x.val+1) (2*y.val+1) (2*z.val+1) (pass411_sound _ _ _ ok) A u
  intro i; fin_cases i
  · exact hx
  · change 3 < multiplicity A u x; omega
  · change 2 < multiplicity A u x; omega
  · change 0 < multiplicity A u x; omega
  · exact hy
  · exact hz

/-- Modular rule usable on a mid-size support (5..8 classes). -/
inductive MidRule where
  | four (x y z : Class)
  | triple (x y z w : Class)
  | twoPair (x y z w : Class)
  | pair (x y z w v : Class)

def checkMidRule (supp : List Class) : MidRule → Bool
  | .four x y z => supp.contains x && supp.contains y && supp.contains z && fastFour x y z
  | .triple x y z w =>
    supp.contains x && supp.contains y && supp.contains z && supp.contains w && fastTriple x y z w
  | .twoPair x y z w =>
    supp.contains x && supp.contains y && supp.contains z && supp.contains w && fastTwoPair x y z w
  | .pair x y z w v =>
    supp.contains x && supp.contains y && supp.contains z && supp.contains w && supp.contains v &&
    fastPair x y z w v

def ruleFires (m : Class → ℕ) : MidRule → Bool
  | .four x _ _ => decide (5 ≤ m x)
  | .triple x _ _ _ => decide (3 ≤ m x)
  | .twoPair x y _ _ => decide (3 ≤ m x && 2 ≤ m y)
  | .pair x _ _ _ _ => decide (2 ≤ m x)

lemma midRule_sound {supp : List Class} {r : MidRule}
    (hchk : checkMidRule supp r = true)
    (A : Finset ℕ) (u : ℤ)
    (hpos : ∀ i ∈ supp, 0 < multiplicity A u i)
    (hfire : ruleFires (multiplicity A u) r = true) : Goal A := by
  cases r with
  | four x y z =>
    simp only [checkMidRule, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    simp only [ruleFires, decide_eq_true_eq] at hfire
    exact applyFourFast hfire (hpos y hchk.1.1.2) (hpos z hchk.1.2) hchk.2
  | triple x y z w =>
    simp only [checkMidRule, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    simp only [ruleFires, decide_eq_true_eq] at hfire
    exact applyTripleFast hfire (hpos y hchk.1.1.1.2) (hpos z hchk.1.1.2) (hpos w hchk.1.2) hchk.2
  | twoPair x y z w =>
    simp only [checkMidRule, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    simp only [ruleFires, Bool.and_eq_true, decide_eq_true_eq] at hfire
    exact applyTwoPairFast hfire.1 hfire.2 (hpos z hchk.1.1.2) (hpos w hchk.1.2) hchk.2
  | pair x y z w v =>
    simp only [checkMidRule, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    simp only [ruleFires, decide_eq_true_eq] at hfire
    exact applyPair hfire (hpos y hchk.1.1.1.1.2) (hpos z hchk.1.1.1.2)
      (hpos w hchk.1.1.2) (hpos v hchk.1.2) hchk.2

/-- Upper bound on class `c` implied by unary rules (`four`, `triple`, `pair`) in `rules`, capped by `cap0`. -/
def ruleCap (cap0 : ℕ) (rules : List MidRule) (c : Class) : ℕ :=
  rules.foldl (fun acc r => match r with
    | .four x _ _ => if x == c then min acc 4 else acc
    | .triple x _ _ _ => if x == c then min acc 2 else acc
    | .pair x _ _ _ _ => if x == c then min acc 1 else acc
    | .twoPair _ _ _ _ => acc) cap0

lemma ruleCap_le_init (cap0 : ℕ) (rules : List MidRule) (c : Class) :
    ruleCap cap0 rules c ≤ cap0 := by
  unfold ruleCap
  suffices ∀ (rs : List MidRule) (acc : ℕ),
      rs.foldl (fun acc r => match r with
        | .four x _ _ => if x == c then min acc 4 else acc
        | .triple x _ _ _ => if x == c then min acc 2 else acc
        | .pair x _ _ _ _ => if x == c then min acc 1 else acc
        | .twoPair _ _ _ _ => acc) acc ≤ acc from this rules cap0
  intro rs
  induction rs with
  | nil => intro acc; exact le_rfl
  | cons r rs ih =>
    intro acc
    refine (ih _).trans ?_
    cases r <;> dsimp only <;> try split <;> omega
    all_goals exact le_rfl

lemma ruleCap_sound (cap0 : ℕ) (rules : List MidRule) (c : Class) (m : Class → ℕ)
    (hcap : m c ≤ cap0) (hno : ∀ r ∈ rules, ruleFires m r = false) :
    m c ≤ ruleCap cap0 rules c := by
  unfold ruleCap
  suffices ∀ (rs : List MidRule) (acc : ℕ), m c ≤ acc →
      (∀ r ∈ rs, ruleFires m r = false) →
      m c ≤ rs.foldl (fun acc r => match r with
        | .four x _ _ => if x == c then min acc 4 else acc
        | .triple x _ _ _ => if x == c then min acc 2 else acc
        | .pair x _ _ _ _ => if x == c then min acc 1 else acc
        | .twoPair _ _ _ _ => acc) acc from this rules cap0 hcap hno
  intro rs
  induction rs with
  | nil => intro acc h _; exact h
  | cons r rs ih =>
    intro acc hacc hr
    apply ih _ _ (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr'))
    have hrf := hr r List.mem_cons_self
    cases r with
    | four x y z =>
      dsimp only
      split
      · rename_i heq
        have hx : x = c := beq_iff_eq.mp heq
        subst hx
        simp only [ruleFires, decide_eq_false_iff_not] at hrf
        omega
      · exact hacc
    | triple x y z w =>
      dsimp only
      split
      · rename_i heq
        have hx : x = c := beq_iff_eq.mp heq
        subst hx
        simp only [ruleFires, decide_eq_false_iff_not] at hrf
        omega
      · exact hacc
    | pair x y z w v =>
      dsimp only
      split
      · rename_i heq
        have hx : x = c := beq_iff_eq.mp heq
        subst hx
        simp only [ruleFires, decide_eq_false_iff_not] at hrf
        omega
      · exact hacc
    | twoPair _ _ _ _ => exact hacc

/-- Check whether every assignment of positive multiplicities summing to `rem` on `cs`,
    bounded above by `min (ub c) m0`, triggers at least one rule in `rules`. -/
def checkMultsAux (rules : List MidRule) (ub : Class → ℕ) (m0 : ℕ) :
    List Class → ℕ → List (Class × ℕ) → Bool
  | [], rem, acc =>
    if rem == 0 then
      let f : Class → ℕ := fun c => match acc.find? (fun p => p.1 == c) with
        | some (_, v) => v
        | none => 0
      rules.any (ruleFires f)
    else true
  | c :: cs, rem, acc =>
    let hi := min (ub c) m0
    let len := cs.length
    -- Prune if impossible to reach rem
    if rem < len + 1 || rem > hi + len * m0 then true
    else
      (List.range hi).all fun k =>
        let v := k + 1
        if v ≤ rem then checkMultsAux rules ub m0 cs (rem - v) ((c, v) :: acc)
        else true

lemma checkMultsAux_sound (rules : List MidRule) (ub : Class → ℕ) (m0 : ℕ)
    (cs : List Class) (rem : ℕ) (acc : List (Class × ℕ))
    (hchk : checkMultsAux rules ub m0 cs rem acc = true)
    (m : Class → ℕ)
    (hnd : cs.Nodup)
    (hdisj : ∀ c ∈ cs, ∀ p ∈ acc, p.1 ≠ c)
    (hacc : ∀ p ∈ acc, m p.1 = p.2)
    (hsupp : ∀ c, c ∉ cs → (∀ p ∈ acc, p.1 ≠ c) → m c = 0)
    (hpos : ∀ c ∈ cs, 1 ≤ m c ∧ m c ≤ min (ub c) m0)
    (hsum : (cs.map m).sum = rem) :
    ∃ r ∈ rules, ruleFires m r = true := by
  induction cs generalizing rem acc with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    subst hsum
    simp only [checkMultsAux, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at hchk
    obtain ⟨r, hr, hfire⟩ := hchk
    refine ⟨r, hr, ?_⟩
    have hfeq : (fun c => match acc.find? (fun p => p.1 == c) with | some (_, v) => v | none => 0) = m := by
      funext c
      cases hf : acc.find? (fun p => p.1 == c) with
      | some p =>
        have hp_eq : (p.1 == c) = true := List.find?_some (p := fun x : Class × ℕ => x.1 == c) hf
        have hp_mem : p ∈ acc := List.mem_of_find?_eq_some hf
        have hpc : p.1 = c := beq_iff_eq.mp hp_eq
        have hpm := hacc p hp_mem
        rw [hpc] at hpm
        exact hpm.symm
      | none =>
        have hnone : ∀ p ∈ acc, p.1 ≠ c := by
          intro p hp heq
          have := List.find?_eq_none.mp hf p hp
          simp [heq] at this
        exact (hsupp c (by simp) hnone).symm
    rwa [hfeq] at hfire
  | cons c cs ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hmc := hpos c List.mem_cons_self
    have hcs_sum : (cs.map m).sum = rem - m c := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    have hcs_lo : cs.length ≤ (cs.map m).sum := by
      have h1 : ∀ x ∈ cs, 1 ≤ m x := fun x hx => (hpos x (List.mem_cons_of_mem _ hx)).1
      clear * - h1
      induction cs with
      | nil => simp
      | cons a as iha =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha1 := h1 a List.mem_cons_self
        have has1 := iha (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        omega
    have hcs_hi : (cs.map m).sum ≤ cs.length * m0 := by
      have h2 : ∀ x ∈ cs, m x ≤ m0 := fun x hx => le_trans (hpos x (List.mem_cons_of_mem _ hx)).2 (Nat.min_le_right _ _)
      clear * - h2
      induction cs with
      | nil => simp
      | cons a as iha =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
        have ha2 := h2 a List.mem_cons_self
        have has2 := iha (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        omega
    simp only [checkMultsAux] at hchk
    have hnot_prune : (rem < cs.length + 1 || rem > min (ub c) m0 + cs.length * m0) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
    rw [hnot_prune] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
    have hk_mem : m c - 1 ∈ List.range (min (ub c) m0) := List.mem_range.mpr (by omega)
    specialize hchk (m c - 1) hk_mem
    have hvc : m c - 1 + 1 = m c := by omega
    rw [hvc] at hchk
    have hle_rem : m c ≤ rem := by simp only [List.map_cons, List.sum_cons] at hsum; omega
    simp only [hle_rem, ↓reduceIte] at hchk
    apply ih (rem - m c) ((c, m c) :: acc) hchk hnd'.2
    · intro x hx p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact fun e => hnd'.1 (by dsimp at e; rw [e]; exact hx)
      · exact hdisj x (List.mem_cons_of_mem _ hx) p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hacc p hp'
    · intro x hx hna
      apply hsupp x
      · intro hxm
        rcases List.mem_cons.mp hxm with hxc | hxm'
        · exact hna (c, m c) List.mem_cons_self hxc.symm
        · exact hx hxm'
      · intro p hp
        exact hna p (List.mem_cons_of_mem _ hp)
    · intro x hx
      exact hpos x (List.mem_cons_of_mem _ hx)
    · exact hcs_sum

def checkMidMod (supp : List Class) (rules : List MidRule) : Bool :=
  let cap0 := if supp.length == 5 then 8 else 4
  decide (5 ≤ supp.length && supp.length ≤ 8) && supp.contains 0 &&
  rules.all (checkMidRule supp) &&
  let ub := ruleCap cap0 rules
  let tail := supp.filter (· != 0)
  (List.range (ub 0)).all fun k =>
    let m0 := k + 1
    if 3 ≤ m0 then checkMultsAux rules ub m0 tail (17 - m0) [(0, m0)]
    else true

theorem checkMidMod_sound (supp : List Class) (rules : List MidRule)
    (hnd : supp.Nodup)
    (hchk : checkMidMod supp rules = true)
    (A : Finset ℕ) (u : ℤ)
    (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = supp.toFinset) : Goal A := by
  set m := multiplicity A u
  have adm := toAdmissible h
  have hlen : (occupied m).card = supp.length := by
    rw [hocc, List.toFinset_card_of_nodup hnd]
  simp only [checkMidMod, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hge5, hle8⟩, h0s⟩, hrules_ok⟩, hmults⟩ := hchk
  have hpos : ∀ i ∈ supp, 0 < m i := by
    intro i hi
    have : i ∈ occupied m := hocc ▸ List.mem_toFinset.mpr hi
    exact (mem_filter.mp this).2
  by_contra hno
  have hno_rule : ∀ r ∈ rules, ruleFires m r = false := by
    intro r hr
    by_contra htf
    have htr : ruleFires m r = true := Bool.eq_true_of_not_eq_false htf
    exact hno (midRule_sound (List.all_eq_true.mp hrules_ok r hr) A u hpos htr)
  set cap0 := if supp.length == 5 then 8 else 4
  have hcap0 : m 0 ≤ cap0 := by
    dsimp [cap0]
    split
    · exact adm.cap
    · rename_i hne5
      have hne5' : supp.length ≠ 5 := by simpa using hne5
      exact adm.wideCap (by rw [hlen]; omega)
  have hsum_occ : ∑ i ∈ occupied m, m i = 17 := by
    rw [← adm.total]
    exact sum_subset (subset_univ _) (fun i _ hi => by simpa [occupied] using hi)
  have hm0_ge3 : 3 ≤ m 0 := by
    have hle_sum : ∑ i ∈ occupied m, m i ≤ ∑ _i ∈ occupied m, m 0 :=
      sum_le_sum (fun i _ => adm.largest i)
    rw [hsum_occ, sum_const, smul_eq_mul, hlen] at hle_sum
    by_contra hlt3
    have hle2 : m 0 ≤ 2 := by omega
    have hmul : supp.length * m 0 ≤ 8 * 2 := Nat.mul_le_mul hle8 hle2
    omega
  have hub_le : ∀ i, m i ≤ ruleCap cap0 rules i := fun i =>
    ruleCap_sound cap0 rules i m ((adm.largest i).trans hcap0) hno_rule
  have hm0_le_ub : m 0 ≤ ruleCap cap0 rules 0 := hub_le 0
  have hmults_all := List.all_eq_true.mp hmults (m 0 - 1) (List.mem_range.mpr (by omega))
  have hm0_eq : m 0 - 1 + 1 = m 0 := by omega
  rw [hm0_eq] at hmults_all
  simp only [hm0_ge3, ↓reduceIte] at hmults_all
  let tail := supp.filter (· != 0)
  have htail_nd : tail.Nodup := hnd.filter _
  have htail_sum : (tail.map m).sum = 17 - m 0 := by
    have hsupp_sum : (supp.map m).sum = 17 := by
      have : (supp.map m).sum = ∑ i ∈ supp.toFinset, m i := by
        rw [List.sum_toFinset _ hnd]
      rw [this, ← hocc, hsum_occ]
    have hpart : (supp.map m).sum = ((supp.filter (· == 0)).map m).sum + ((supp.filter (· != 0)).map m).sum := by
      clear * -
      induction supp with
      | nil => simp
      | cons a as ih =>
        by_cases h : a = 0
        · subst h; simp [ih]; omega
        · simp [h, ih]; omega
    have hzero_list : supp.filter (· == 0) = [0] := by
      have h0mem : (0 : Class) ∈ supp.filter (· == 0) := List.mem_filter.mpr ⟨h0s, by simp⟩
      have hnd0 : (supp.filter (· == 0)).Nodup := hnd.filter _
      cases hf : supp.filter (· == 0) with
      | nil => rw [hf] at h0mem; simp at h0mem
      | cons a as =>
        rw [hf] at h0mem hnd0
        have ha0 : a = 0 := by
          have : a ∈ supp.filter (· == 0) := by rw [hf]; exact List.mem_cons_self
          exact beq_iff_eq.mp (List.mem_filter.mp this).2
        subst ha0
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb0 : b = 0 := by
            have : b ∈ supp.filter (· == 0) := by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
            exact beq_iff_eq.mp (List.mem_filter.mp this).2
          subst hb0
          have := (List.nodup_cons.mp hnd0).1
          exact (this List.mem_cons_self).elim
    rw [hzero_list] at hpart
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hpart
    dsimp [tail]; omega
  obtain ⟨r, hr, hfire⟩ := checkMultsAux_sound rules (ruleCap cap0 rules) (m 0) tail (17 - m 0) [(0, m 0)]
    hmults_all m htail_nd
    (by intro c hc p hp; simp only [List.mem_singleton] at hp; subst hp
        have := (List.mem_filter.mp hc).2; simp at this; exact Ne.symm this)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl)
    (by intro c hnt hna
        have hnc0 : c ≠ 0 := fun e => hna (0, m 0) List.mem_cons_self e.symm
        have hns : c ∉ supp := fun hs => hnt (List.mem_filter.mpr ⟨hs, by simp [hnc0]⟩)
        have hno_occ : c ∉ occupied m := by rw [hocc, List.mem_toFinset]; exact hns
        simpa [occupied] using hno_occ)
    (by intro c hc
        have hcs := (List.mem_filter.mp hc).1
        exact ⟨hpos c hcs, le_min (hub_le c) (adm.largest c)⟩)
    htail_sum
  have := hno_rule r hr
  rw [hfire] at this
  contradiction

/-- Certificate tree for mid-size supports (5..8 classes). -/
inductive TreeMid where
  | small
  | triple0 (x y z : Class)
  | modLeaf (rules : List MidRule)
  | exc (idx : ℕ)
  | split (v : Class) (yes no : TreeMid)

def checkTreeMid (excs : Array (List Class)) : List Class → List Class → TreeMid → Bool
  | fixed, avail, .small => decide (fixed.length + avail.length < 5)
  | fixed, _, .triple0 x y z =>
    fixed.contains x && fixed.contains y && fixed.contains z &&
    fastAnchor (2*x.val+1) (2*y.val+1) (2*z.val+1)
  | fixed, avail, .modLeaf rules =>
    (avail.isEmpty || fixed.length == 8) && checkMidMod fixed rules
  | fixed, avail, .exc idx =>
    (avail.isEmpty || fixed.length == 8) &&
    match excs[idx]? with
    | none => false
    | some s => fixed.all (fun i => s.contains i) && s.all (fun i => fixed.contains i)
  | fixed, avail, .split v yes no =>
    avail.contains v &&
    checkTreeMid excs (v :: fixed) (avail.erase v) yes &&
    checkTreeMid excs fixed (avail.erase v) no

theorem checkTreeMid_sound (excs : Array (List Class))
    (hexcs : ∀ (idx : ℕ) (s : List Class), excs[idx]? = some s →
      ∀ (A : Finset ℕ) (u : ℤ), Constraints A u →
        occupied (multiplicity A u) = s.toFinset → Goal A)
    (t : TreeMid) (fixed avail : List Class)
    (ok : checkTreeMid excs fixed avail t = true)
    (hnd : fixed.Nodup)
    (hnda : avail.Nodup)
    (hdisj : ∀ i ∈ fixed, i ∉ avail)
    (A : Finset ℕ) (u : ℤ)
    (h : Constraints A u)
    (h5 : 5 ≤ (occupied (multiplicity A u)).card)
    (h8 : (occupied (multiplicity A u)).card ≤ 8)
    (hfix : ∀ i ∈ fixed, i ∈ occupied (multiplicity A u))
    (hcov : ∀ i ∈ occupied (multiplicity A u), i ∈ fixed ∨ i ∈ avail) : Goal A := by
  set m := multiplicity A u
  have adm := toAdmissible h
  have hsum_occ : ∑ i ∈ occupied m, m i = 17 := by
    rw [← adm.total]
    exact sum_subset (subset_univ _) (fun i _ hi => by simpa [occupied] using hi)
  have hm0_ge3 : 3 ≤ m 0 := by
    have hle_sum : ∑ i ∈ occupied m, m i ≤ ∑ _i ∈ occupied m, m 0 :=
      sum_le_sum (fun i _ => adm.largest i)
    rw [hsum_occ, sum_const, smul_eq_mul] at hle_sum
    by_contra hlt3
    have hle2 : m 0 ≤ 2 := by omega
    have hmul : (occupied m).card * m 0 ≤ 8 * 2 := Nat.mul_le_mul h8 hle2
    omega
  induction t generalizing fixed avail with
  | small =>
    have hlt : fixed.length + avail.length < 5 := of_decide_eq_true ok
    have hsub : occupied m ⊆ fixed.toFinset ∪ avail.toFinset := by
      intro i hi
      rcases hcov i hi with hf | ha
      · exact mem_union_left _ (List.mem_toFinset.mpr hf)
      · exact mem_union_right _ (List.mem_toFinset.mpr ha)
    have hb : (occupied m).card ≤ fixed.length + avail.length :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (List.toFinset_card_le fixed) (List.toFinset_card_le avail)))
    omega
  | triple0 x y z =>
    simp only [checkTreeMid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hfa⟩ := ok
    apply tripleRule 1 (2*x.val+1) (2*y.val+1) (2*z.val+1) (fastAnchor_sound _ _ _ hfa) A u
    intro i; fin_cases i
    · exact hm0_ge3
    · change 1 < m 0; omega
    · change 0 < m 0; omega
    · exact (mem_filter.mp (hfix x hx)).2
    · exact (mem_filter.mp (hfix y hy)).2
    · exact (mem_filter.mp (hfix z hz)).2
  | modLeaf rules =>
    simp only [checkTreeMid, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at ok
    obtain ⟨hend, hmod⟩ := ok
    have hocc : occupied m = fixed.toFinset := by
      rcases hend with rfl | hlen8
      · ext i; simp only [List.mem_toFinset]
        exact ⟨fun hi => (hcov i hi).resolve_right (by simp), hfix i⟩
      · symm
        apply eq_of_subset_of_card_le
        · intro i hi; exact hfix i (List.mem_toFinset.mp hi)
        · rw [List.toFinset_card_of_nodup hnd, hlen8]; exact h8
    exact checkMidMod_sound fixed rules hnd hmod A u h hocc
  | exc idx =>
    simp only [checkTreeMid, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at ok
    obtain ⟨hend, hmatch⟩ := ok
    have hocc_fix : occupied m = fixed.toFinset := by
      rcases hend with rfl | hlen8
      · ext i; simp only [List.mem_toFinset]
        exact ⟨fun hi => (hcov i hi).resolve_right (by simp), hfix i⟩
      · symm
        apply eq_of_subset_of_card_le
        · intro i hi; exact hfix i (List.mem_toFinset.mp hi)
        · rw [List.toFinset_card_of_nodup hnd, hlen8]; exact h8
    cases he : excs[idx]? with
    | none => simp [he] at hmatch
    | some s =>
      simp only [he, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmatch
      have hocc : occupied m = s.toFinset := by
        rw [hocc_fix]; ext i; simp only [List.mem_toFinset]
        exact ⟨hmatch.1 i, hmatch.2 i⟩
      exact hexcs idx s he A u h hocc
  | split v yes no ihy ihn =>
    simp only [checkTreeMid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨hv, hy⟩, hn⟩ := ok
    have hnv : v ∉ fixed := fun hvf => hdisj v hvf hv
    by_cases hvs : v ∈ occupied m
    · apply ihy (v :: fixed) (avail.erase v) hy (List.nodup_cons.mpr ⟨hnv, hnd⟩) (hnda.erase v)
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hnda.not_mem_erase
        · exact fun hm => hdisj i hi' (List.mem_of_mem_erase hm)
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hvs
        · exact hfix i hi'
      · intro i hi
        by_cases e : i = v
        · exact Or.inl (e ▸ List.mem_cons_self)
        · rcases hcov i hi with hf | ha
          · exact Or.inl (List.mem_cons_of_mem _ hf)
          · exact Or.inr (List.mem_erase_of_ne e |>.mpr ha)
    · apply ihn fixed (avail.erase v) hn hnd (hnda.erase v)
      · intro i hi hm; exact hdisj i hi (List.mem_of_mem_erase hm)
      · exact hfix
      · intro i hi
        rcases hcov i hi with hf | ha
        · exact Or.inl hf
        · have ne : i ≠ v := fun e => hvs (e ▸ hi)
          exact Or.inr (List.mem_erase_of_ne ne |>.mpr ha)

def mapsClassBool (k r s : ℤ) : Bool :=
  decide (0 < s) && decide (s < 64) && (decide ((k * r) % 128 = s) || decide ((-(k * r)) % 128 = s))

def transformsBool (k : ℤ) (p q : Profile) : Bool :=
  decide (k ≠ 0) && q.all (fun y => p.any (fun x => decide (y.2 ≤ x.2) && mapsClassBool k x.1 y.1))

lemma transformsBool_sound {k : ℤ} {p q : Profile} (h : transformsBool k p q = true) :
    Transforms k p q := by
  simp only [transformsBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, mapsClassBool, Bool.or_eq_true] at h
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨x, hx, hle, ⟨⟨hpos, hlt⟩, hmod⟩⟩ := h.2 y hy
  exact ⟨x, hx, hle, hpos, hlt, hmod⟩

def checkMultsPolyAux (rules : List MidRule) (polys : List (ℤ × Profile)) (ub : Class → ℕ) (m0 : ℕ) :
    List Class → ℕ → List (Class × ℕ) → Bool
  | [], rem, acc =>
    if rem == 0 then
      let f : Class → ℕ := fun c => match acc.find? (fun p => p.1 == c) with
        | some (_, v) => v
        | none => 0
      rules.any (ruleFires f) ||
      let prof : Profile := acc.map (fun (c, v) => (representative c, v))
      polys.any (fun (k, q) => transformsBool k prof q)
    else true
  | c :: cs, rem, acc =>
    let hi := min (ub c) m0
    let len := cs.length
    if rem < len + 1 || rem > hi + len * m0 then true
    else
      (List.range hi).all fun k =>
        let v := k + 1
        if v ≤ rem then checkMultsPolyAux rules polys ub m0 cs (rem - v) ((c, v) :: acc)
        else true

lemma checkMultsPolyAux_sound (rules : List MidRule) (polys : List (ℤ × Profile))
    (ub : Class → ℕ) (m0 : ℕ)
    (cs : List Class) (rem : ℕ) (acc : List (Class × ℕ))
    (hchk : checkMultsPolyAux rules polys ub m0 cs rem acc = true)
    (m : Class → ℕ)
    (hnd : cs.Nodup)
    (hdisj : ∀ c ∈ cs, ∀ p ∈ acc, p.1 ≠ c)
    (hacc : ∀ p ∈ acc, m p.1 = p.2)
    (hsupp : ∀ c, c ∉ cs → (∀ p ∈ acc, p.1 ≠ c) → m c = 0)
    (hpos : ∀ c ∈ cs, 1 ≤ m c ∧ m c ≤ min (ub c) m0)
    (hsum : (cs.map m).sum = rem) :
    (∃ r ∈ rules, ruleFires m r = true) ∨
    (∃ kq ∈ polys, ∃ prof : Profile, (∀ x ∈ prof, ∃ c, x = (representative c, m c)) ∧ Transforms kq.1 prof kq.2) := by
  induction cs generalizing rem acc with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    subst hsum
    simp only [checkMultsPolyAux, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at hchk
    rcases hchk with ⟨r, hr, hfire⟩ | ⟨⟨k, q⟩, hkq, htr⟩
    · left
      refine ⟨r, hr, ?_⟩
      have hfeq : (fun c => match acc.find? (fun p => p.1 == c) with | some (_, v) => v | none => 0) = m := by
        funext c
        cases hf : acc.find? (fun p => p.1 == c) with
        | some p =>
          have hp_eq : (p.1 == c) = true := List.find?_some (p := fun x : Class × ℕ => x.1 == c) hf
          have hp_mem : p ∈ acc := List.mem_of_find?_eq_some hf
          have hpc : p.1 = c := beq_iff_eq.mp hp_eq
          have hpm := hacc p hp_mem
          rw [hpc] at hpm
          exact hpm.symm
        | none =>
          have hnone : ∀ p ∈ acc, p.1 ≠ c := by
            intro p hp heq
            have := List.find?_eq_none.mp hf p hp
            simp [heq] at this
          exact (hsupp c (by simp) hnone).symm
      rwa [hfeq] at hfire
    · right
      refine ⟨(k, q), hkq, acc.map (fun p => (representative p.1, p.2)), ?_, transformsBool_sound htr⟩
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨p.1, by rw [hacc p hp]⟩
  | cons c cs ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hmc := hpos c List.mem_cons_self
    have hcs_sum : (cs.map m).sum = rem - m c := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    have hcs_lo : cs.length ≤ (cs.map m).sum := by
      have h1 : ∀ x ∈ cs, 1 ≤ m x := fun x hx => (hpos x (List.mem_cons_of_mem _ hx)).1
      clear * - h1
      induction cs with
      | nil => simp
      | cons a as iha =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha1 := h1 a List.mem_cons_self
        have has1 := iha (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        omega
    have hcs_hi : (cs.map m).sum ≤ cs.length * m0 := by
      have h2 : ∀ x ∈ cs, m x ≤ m0 := fun x hx => le_trans (hpos x (List.mem_cons_of_mem _ hx)).2 (Nat.min_le_right _ _)
      clear * - h2
      induction cs with
      | nil => simp
      | cons a as iha =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
        have ha2 := h2 a List.mem_cons_self
        have has2 := iha (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        omega
    simp only [checkMultsPolyAux] at hchk
    have hnot_prune : (rem < cs.length + 1 || rem > min (ub c) m0 + cs.length * m0) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
    rw [hnot_prune] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
    have hk_mem : m c - 1 ∈ List.range (min (ub c) m0) := List.mem_range.mpr (by omega)
    specialize hchk (m c - 1) hk_mem
    have hvc : m c - 1 + 1 = m c := by omega
    rw [hvc] at hchk
    have hle_rem : m c ≤ rem := by simp only [List.map_cons, List.sum_cons] at hsum; omega
    simp only [hle_rem, ↓reduceIte] at hchk
    apply ih (rem - m c) ((c, m c) :: acc) hchk hnd'.2
    · intro x hx p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact fun e => hnd'.1 (by dsimp at e; rw [e]; exact hx)
      · exact hdisj x (List.mem_cons_of_mem _ hx) p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hacc p hp'
    · intro x hx hna
      apply hsupp x
      · intro hxm
        rcases List.mem_cons.mp hxm with hxc | hxm'
        · exact hna (c, m c) List.mem_cons_self hxc.symm
        · exact hx hxm'
      · intro p hp
        exact hna p (List.mem_cons_of_mem _ hp)
    · intro x hx
      exact hpos x (List.mem_cons_of_mem _ hx)
    · exact hcs_sum

def checkMidPoly (supp : List Class) (rules : List MidRule) (polys : List (ℤ × Profile)) : Bool :=
  let cap0 := if supp.length == 5 then 8 else 4
  decide (5 ≤ supp.length && supp.length ≤ 8) && supp.contains 0 &&
  rules.all (checkMidRule supp) &&
  let ub := ruleCap cap0 rules
  let tail := supp.filter (· != 0)
  (List.range (ub 0)).all fun k =>
    let m0 := k + 1
    if 3 ≤ m0 then checkMultsPolyAux rules polys ub m0 tail (17 - m0) [(0, m0)]
    else true

theorem checkMidPoly_sound (supp : List Class) (rules : List MidRule) (polys : List (ℤ × Profile))
    (hnd : supp.Nodup)
    (hpolys : ∀ kq ∈ polys, Solved kq.2)
    (hchk : checkMidPoly supp rules polys = true)
    (A : Finset ℕ) (u : ℤ)
    (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = supp.toFinset) : Goal A := by
  set m := multiplicity A u
  have adm := toAdmissible h
  have hlen : (occupied m).card = supp.length := by
    rw [hocc, List.toFinset_card_of_nodup hnd]
  simp only [checkMidPoly, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hge5, hle8⟩, h0s⟩, hrules_ok⟩, hmults⟩ := hchk
  have hpos : ∀ i ∈ supp, 0 < m i := by
    intro i hi
    have : i ∈ occupied m := hocc ▸ List.mem_toFinset.mpr hi
    exact (mem_filter.mp this).2
  by_contra hno
  have hno_rule : ∀ r ∈ rules, ruleFires m r = false := by
    intro r hr
    by_contra htf
    have htr : ruleFires m r = true := Bool.eq_true_of_not_eq_false htf
    exact hno (midRule_sound (List.all_eq_true.mp hrules_ok r hr) A u hpos htr)
  set cap0 := if supp.length == 5 then 8 else 4
  have hcap0 : m 0 ≤ cap0 := by
    dsimp [cap0]
    split
    · exact adm.cap
    · rename_i hne5
      have hne5' : supp.length ≠ 5 := by simpa using hne5
      exact adm.wideCap (by rw [hlen]; omega)
  have hsum_occ : ∑ i ∈ occupied m, m i = 17 := by
    rw [← adm.total]
    exact sum_subset (subset_univ _) (fun i _ hi => by simpa [occupied] using hi)
  have hm0_ge3 : 3 ≤ m 0 := by
    have hle_sum : ∑ i ∈ occupied m, m i ≤ ∑ _i ∈ occupied m, m 0 :=
      sum_le_sum (fun i _ => adm.largest i)
    rw [hsum_occ, sum_const, smul_eq_mul, hlen] at hle_sum
    by_contra hlt3
    have hle2 : m 0 ≤ 2 := by omega
    have hmul : supp.length * m 0 ≤ 8 * 2 := Nat.mul_le_mul hle8 hle2
    omega
  have hub_le : ∀ i, m i ≤ ruleCap cap0 rules i := fun i =>
    ruleCap_sound cap0 rules i m ((adm.largest i).trans hcap0) hno_rule
  have hm0_le_ub : m 0 ≤ ruleCap cap0 rules 0 := hub_le 0
  have hmults_all := List.all_eq_true.mp hmults (m 0 - 1) (List.mem_range.mpr (by omega))
  have hm0_eq : m 0 - 1 + 1 = m 0 := by omega
  rw [hm0_eq] at hmults_all
  simp only [hm0_ge3, ↓reduceIte] at hmults_all
  let tail := supp.filter (· != 0)
  have htail_nd : tail.Nodup := hnd.filter _
  have htail_sum : (tail.map m).sum = 17 - m 0 := by
    have hsupp_sum : (supp.map m).sum = 17 := by
      have : (supp.map m).sum = ∑ i ∈ supp.toFinset, m i := by
        rw [List.sum_toFinset _ hnd]
      rw [this, ← hocc, hsum_occ]
    have hpart : (supp.map m).sum = ((supp.filter (· == 0)).map m).sum + ((supp.filter (· != 0)).map m).sum := by
      clear * -
      induction supp with
      | nil => simp
      | cons a as ih =>
        by_cases h : a = 0
        · subst h; simp [ih]; omega
        · simp [h, ih]; omega
    have hzero_list : supp.filter (· == 0) = [0] := by
      have h0mem : (0 : Class) ∈ supp.filter (· == 0) := List.mem_filter.mpr ⟨h0s, by simp⟩
      have hnd0 : (supp.filter (· == 0)).Nodup := hnd.filter _
      cases hf : supp.filter (· == 0) with
      | nil => rw [hf] at h0mem; simp at h0mem
      | cons a as =>
        rw [hf] at h0mem hnd0
        have ha0 : a = 0 := by
          have : a ∈ supp.filter (· == 0) := by rw [hf]; exact List.mem_cons_self
          exact beq_iff_eq.mp (List.mem_filter.mp this).2
        subst ha0
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb0 : b = 0 := by
            have : b ∈ supp.filter (· == 0) := by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
            exact beq_iff_eq.mp (List.mem_filter.mp this).2
          subst hb0
          have := (List.nodup_cons.mp hnd0).1
          exact (this List.mem_cons_self).elim
    rw [hzero_list] at hpart
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hpart
    dsimp [tail]; omega
  rcases checkMultsPolyAux_sound rules polys (ruleCap cap0 rules) (m 0) tail (17 - m 0) [(0, m 0)]
    hmults_all m htail_nd
    (by intro c hc p hp; simp only [List.mem_singleton] at hp; subst hp
        have := (List.mem_filter.mp hc).2; simp at this; exact Ne.symm this)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl)
    (by intro c hnt hna
        have hnc0 : c ≠ 0 := fun e => hna (0, m 0) List.mem_cons_self e.symm
        have hns : c ∉ supp := fun hs => hnt (List.mem_filter.mpr ⟨hs, by simp [hnc0]⟩)
        have hno_occ : c ∉ occupied m := by rw [hocc, List.mem_toFinset]; exact hns
        simpa [occupied] using hno_occ)
    (by intro c hc
        have hcs := (List.mem_filter.mp hc).1
        exact ⟨hpos c hcs, le_min (hub_le c) (adm.largest c)⟩)
    htail_sum with ⟨r, hr, hfire⟩ | ⟨kq, hkq, prof, hprof, htr⟩
  · have := hno_rule r hr
    rw [hfire] at this
    contradiction
  · apply hno
    apply symmetry htr (hpolys kq hkq) A u
    intro x hx
    obtain ⟨c, rfl⟩ := hprof x hx
    exact le_rfl

#print axioms checkMidMod_sound
#print axioms checkMidPoly_sound
#print axioms checkTreeMid_sound
end H17Proof
