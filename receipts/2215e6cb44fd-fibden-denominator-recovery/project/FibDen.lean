import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace FibDen
open Finset

private theorem sum_den_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ b) : (∑ i ∈ s, f i).den ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h i (by simp))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))

private lemma val_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p := (Nat.factorization_le_iff_dvd ha hb).mpr h p

private lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (p e : ℕ)
    (h : ∀ i ∈ s, (f i).den.factorization p ≤ e) :
    (∑ i ∈ s, f i).den.factorization p ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply le_trans (val_dvd (Rat.den_nz _) (Nat.lcm_ne_zero (Rat.den_nz _) (Rat.den_nz _))
      (Rat.add_den_dvd_lcm _ _) p)
    rw [Nat.factorization_lcm (Rat.den_nz _) (Rat.den_nz _)]
    exact max_le (h i (by simp)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem denominator_recovery {ι : Type*} (s : Finset ι) (f : ι → ℚ) {b : ℕ} (hb : b ≠ 0)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((f i).den.gcd (f j).den) ∣ b)
    (i : ι) (hi : i ∈ s) : (f i).den ∣ (∑ j ∈ s, f j).den.lcm b := by
  classical
  apply (Nat.factorization_le_iff_dvd (Rat.den_nz _) (Nat.lcm_ne_zero (Rat.den_nz _) hb)).mp
  intro p
  rw [Nat.factorization_lcm (Rat.den_nz _) hb]
  change _ ≤ max _ _
  by_cases h : (f i).den.factorization p ≤ b.factorization p
  · exact le_max_of_le_right h
  have rest := val_sum (s.erase i) f p (b.factorization p) (by
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have v := val_dvd (Nat.gcd_pos_of_pos_left _ (f i).den_pos).ne' hb
      (pair i hi j hmem hne.symm) p
    rw [Nat.factorization_gcd (Rat.den_nz _) (Rat.den_nz _)] at v
    exact (min_le_iff.mp v).resolve_left h)
  have eq : f i = (∑ j ∈ s, f j) - ∑ j ∈ s.erase i, f j := by
    rw [← Finset.add_sum_erase s f hi, add_sub_cancel_right]
  have dvd := Rat.sub_den_dvd_lcm (∑ j ∈ s, f j) (∑ j ∈ s.erase i, f j)
  rw [← eq] at dvd
  have v := val_dvd (Rat.den_nz _) (Nat.lcm_ne_zero (Rat.den_nz _) (Rat.den_nz _)) dvd p
  rw [Nat.factorization_lcm (Rat.den_nz _) (Rat.den_nz _)] at v
  exact v.trans (max_le_max_left _ rest)

theorem product_bound {ι : Type*} (s : Finset ι) (f : ι → ℚ) {b : ℕ} (hb : b ≠ 0)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((f i).den.gcd (f j).den) ∣ b) :
    (∏ i ∈ s, (f i).den) ∣ (∑ i ∈ s, f i).den * b ^ s.card := by
  classical
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _))
    (mul_ne_zero (Rat.den_nz _) (pow_ne_zero _ hb))).mp
  intro p
  rw [Nat.factorization_prod_apply (fun _ _ => Rat.den_nz _),
    Nat.factorization_mul (Rat.den_nz _) (pow_ne_zero _ hb), Nat.factorization_pow]
  change (∑ i ∈ s, (f i).den.factorization p) ≤
    (∑ i ∈ s, f i).den.factorization p + s.card * b.factorization p
  by_cases small : ∀ i ∈ s, (f i).den.factorization p ≤ b.factorization p
  · exact (s.sum_le_card_nsmul _ _ small).trans (Nat.le_add_left ..)
  push Not at small
  obtain ⟨i, hi, hbig⟩ := small
  have rest : ∀ j ∈ s.erase i, (f j).den.factorization p ≤ b.factorization p := by
    intro j hj
    obtain ⟨hne, hmem⟩ := mem_erase.mp hj
    have v := val_dvd (Nat.gcd_pos_of_pos_left _ (f i).den_pos).ne' hb (pair i hi j hmem hne.symm) p
    rw [Nat.factorization_gcd (Rat.den_nz _) (Rat.den_nz _)] at v
    exact (min_le_iff.mp v).resolve_left (by omega)
  have v := val_dvd (Rat.den_nz _) (Nat.lcm_ne_zero (Rat.den_nz _) hb)
    (denominator_recovery s f hb pair i hi) p
  rw [Nat.factorization_lcm (Rat.den_nz _) hb] at v
  have vi := (le_max_iff.mp v).resolve_right (by omega)
  rw [← Finset.add_sum_erase s (fun j => (f j).den.factorization p) hi]
  exact Nat.add_le_add vi (((s.erase i).sum_le_card_nsmul _ _ rest).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset ..))))

def term (k i : ℕ) : ℚ := ((Nat.fib i : ℚ)⁻¹)^k

def common (n k : ℕ) : ℕ := (Icc 1 n).lcm (fun i => Nat.fib i ^ k)

private lemma term_den {i : ℕ} (hi : 0 < i) (k : ℕ) : (term k i).den = Nat.fib i ^ k := by
  simp [term, (Nat.fib_pos.mpr hi).ne']

theorem half_interval (n k : ℕ) :
    (∑ i ∈ Icc 1 n, term k i).den.lcm (common (n/2) k) = common n k := by
  classical
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · apply sum_den_dvd
      intro i hi
      rw [term_den (mem_Icc.mp hi).1]
      exact Finset.dvd_lcm hi
    · exact Finset.lcm_mono (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by
        have := (mem_Icc.mp hi).2; omega⟩)
  · apply Finset.lcm_dvd
    intro i hi
    rw [← term_den (mem_Icc.mp hi).1]
    apply denominator_recovery (Icc 1 n) (term k) (Finset.lcm_ne_zero_iff.mpr ?_) _ i hi
    · intro j hj
      exact pow_ne_zero _ (Nat.fib_pos.mpr (mem_Icc.mp hj).1).ne'
    · intro u hu v hv huv
      obtain ⟨hup, hun⟩ := mem_Icc.mp hu
      obtain ⟨hvp, hvn⟩ := mem_Icc.mp hv
      have hg : u.gcd v ≤ n/2 := by
        by_contra! h
        have h₁ := Nat.eq_of_dvd_of_lt_two_mul (by omega : u ≠ 0) (Nat.gcd_dvd_left u v) (by omega)
        have h₂ := Nat.eq_of_dvd_of_lt_two_mul (by omega : v ≠ 0) (Nat.gcd_dvd_right u v) (by omega)
        exact huv (h₁.trans h₂.symm)
      rw [term_den hup, term_den hvp, Nat.pow_gcd_pow,
        ← Nat.fib_gcd]
      exact Finset.dvd_lcm (f := fun j => Nat.fib j ^ k)
        (mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left v hup, hg⟩)

private lemma window_pair (a m k : ℕ) (ha : 0 < a) {u v : ℕ}
    (hu : u ∈ Icc a (a+m)) (hv : v ∈ Icc a (a+m)) (huv : u ≠ v) :
    (term k u).den.gcd (term k v).den ∣ common m k := by
  obtain ⟨hu₁, hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
  have hg : u.gcd v ≤ m := by
    rcases lt_or_gt_of_ne huv with h | h
    · have hd := Nat.dvd_sub (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_left u v)
      have := Nat.le_of_dvd (by omega : 0 < v-u) hd
      omega
    · have hd := Nat.dvd_sub (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)
      have := Nat.le_of_dvd (by omega : 0 < u-v) hd
      omega
  rw [term_den (ha.trans_le hu₁), term_den (ha.trans_le hv₁),
    Nat.pow_gcd_pow,
    ← Nat.fib_gcd]
  exact Finset.dvd_lcm (f := fun j => Nat.fib j ^ k)
    (mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left v (ha.trans_le hu₁), hg⟩)

theorem window (a m k : ℕ) (ha : 0 < a) :
    let s := Icc a (a+m)
    (∑ i ∈ s, term k i).den.lcm (common m k) =
      (s.lcm (fun i => Nat.fib i ^ k)).lcm (common m k) := by
  dsimp only
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd _ (Nat.dvd_lcm_right ..)
    apply Dvd.dvd.trans _ (Nat.dvd_lcm_left ..)
    apply sum_den_dvd
    intro i hi
    rw [term_den (ha.trans_le (mem_Icc.mp hi).1)]
    exact Finset.dvd_lcm hi
  · apply Nat.lcm_dvd _ (Nat.dvd_lcm_right ..)
    apply Finset.lcm_dvd
    intro i hi
    rw [← term_den (ha.trans_le (mem_Icc.mp hi).1)]
    apply denominator_recovery (Icc a (a+m)) (term k) (Finset.lcm_ne_zero_iff.mpr ?_) _ i hi
    · intro j hj
      exact pow_ne_zero _ (Nat.fib_pos.mpr (mem_Icc.mp hj).1).ne'
    · exact fun _ hu _ hv => window_pair a m k ha hu hv

def blockProduct (a m k : ℕ) : ℕ := ∏ j ∈ range (m+1), Nat.fib (a+j)^k

def clearedNumerator (a m k : ℕ) : ℕ := ∑ i ∈ range (m+1),
  ∏ j ∈ (range (m+1)).erase i, Nat.fib (a+j)^k

def loss (a m k : ℕ) : ℕ := (blockProduct a m k).gcd (clearedNumerator a m k)

theorem reduced_block (a m k : ℕ) (ha : 0 < a) :
    (∑ i ∈ range (m+1), term k (a+i)).den * loss a m k = blockProduct a m k := by
  let P := blockProduct a m k
  let E := clearedNumerator a m k
  have hn (i : ℕ) : Nat.fib (a+i)^k ≠ 0 := pow_ne_zero _ (Nat.fib_pos.mpr (by omega)).ne'
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have he : (∑ i ∈ range (m+1), term k (a+i)) = (E : ℚ) / P := by
    apply (eq_div_iff (by exact_mod_cast hp)).mpr
    rw [Finset.sum_mul]
    dsimp [E, clearedNumerator]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [P, blockProduct, term]
    rw [← Finset.mul_prod_erase (range (m+1)) (fun j => Nat.fib (a+j)^k) hi]
    push_cast
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by exact_mod_cast hn i), one_mul]
  rw [he]
  change ((E : ℚ) / P).den * P.gcd E = P
  rw [show (E : ℚ) / P = Rat.divInt (E : ℤ) (P : ℤ) by simp [Rat.divInt_eq_div], Rat.den_divInt]
  simpa [hp] using (Nat.div_mul_cancel (Nat.gcd_dvd_left P E))

theorem bounded_loss (a m k : ℕ) (ha : 0 < a) : loss a m k ∣ common m k ^ (m+1) := by
  have h := product_bound (range (m+1)) (fun i => term k (a+i))
    (b := common m k) (Finset.lcm_ne_zero_iff.mpr (fun j hj =>
      pow_ne_zero _ (Nat.fib_pos.mpr (mem_Icc.mp hj).1).ne')) (by
        intro i hi j hj hh
        apply window_pair a m k ha <;> simp_all [mem_Icc])
  have hd (i : ℕ) := term_den (by omega : 0 < a+i) k
  simp only [Finset.card_range, hd] at h
  change blockProduct a m k ∣ _ at h
  rw [← reduced_block a m k ha] at h
  exact Nat.dvd_of_mul_dvd_mul_left (Rat.den_pos _) h

private theorem fibonacci_period (M : ℕ) (hM : 0 < M) :
    ∃ t > 0, ∀ a, Nat.fib (a+t) ≡ Nat.fib a [MOD M] := by
  let residue (i : ℕ) : Fin M := ⟨Nat.fib i % M, Nat.mod_lt _ hM⟩
  let state (i : ℕ) := (residue i, residue (i+1))
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite state
  suffices start : ∀ i j, i < j → state i = state j →
      ∃ t > 0, ∀ a, Nat.fib (a+t) ≡ Nat.fib a [MOD M] by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact start i j hlt h
    · exact start j i hgt h.symm
  intro i j hij eq
  let t := j-i
  let R (a : ℕ) := Nat.fib (a+t) ≡ Nat.fib a [MOD M] ∧
    Nat.fib (a+t+1) ≡ Nat.fib (a+1) [MOD M]
  have step (a : ℕ) : R (a+1) ↔ R a := by
    dsimp only [R]
    rw [show a+1+t=a+t+1 by omega, Nat.fib_add_two (n := a+t), Nat.fib_add_two (n := a)]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.add_right_cancel h₂,h₁⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₂,h₁.add h₂⟩⟩
  have base (a : ℕ) : R a ↔ R 0 := by
    induction a with
    | zero => rfl
    | succ a ih => exact (step a).trans ih
  have r : R i := by
    dsimp only [R]
    rw [show i+t=j by dsimp [t]; omega]
    exact ⟨congrArg (fun x : Fin M × Fin M => x.1.val) eq.symm,
      congrArg (fun x : Fin M × Fin M => x.2.val) eq.symm⟩
  exact ⟨t, by dsimp [t]; omega, fun a => ((base a).mpr ((base i).mp r)).1⟩

theorem periodic_loss (m k : ℕ) :
    ∃ t > 0, ∀ a > 0, loss (a+t) m k = loss a m k := by
  let M := common m k ^ (m+1)
  have hM : M ≠ 0 := pow_ne_zero _ (Finset.lcm_ne_zero_iff.mpr (fun j hj =>
    pow_ne_zero _ (Nat.fib_pos.mpr (mem_Icc.mp hj).1).ne'))
  obtain ⟨t, ht, per⟩ := fibonacci_period M (Nat.pos_of_ne_zero hM)
  refine ⟨t, ht, ?_⟩
  intro a ha
  have h (i : ℕ) : Nat.fib (a+t+i)^k ≡ Nat.fib (a+i)^k [MOD M] := by
    rw [show a+t+i=a+i+t by omega]
    exact (per (a+i)).pow k
  have hp : blockProduct (a+t) m k ≡ blockProduct a m k [MOD M] :=
    Nat.ModEq.prod (fun i _ => h i)
  have he : clearedNumerator (a+t) m k ≡ clearedNumerator a m k [MOD M] :=
    Nat.ModEq.sum (fun _ _ => Nat.ModEq.prod (fun j _ => h j))
  have cut (b : ℕ) (hb : 0 < b) :
      loss b m k = (blockProduct b m k).gcd ((clearedNumerator b m k).gcd M) := by
    rw [← Nat.gcd_assoc, ← loss, Nat.gcd_eq_left (bounded_loss b m k hb)]
  rw [cut (a+t) (by omega), cut a ha, he.gcd_eq]
  exact (hp.of_dvd (Nat.gcd_dvd_right _ _)).gcd_eq

end FibDen
