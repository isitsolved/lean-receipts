import PermUnique

namespace Blockwise
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n r : ℕ}

lemma strict_fixed (f : Fin r → Fin r) (hf : StrictMono f) (i : Fin r) : f i = i := by
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · have H (m : ℕ) : ∃ t, f t < t ∧ (t:Fin r).val + m ≤ i.val := by
      induction m with
      | zero => exact ⟨i,h,by omega⟩
      | succ m ih =>
        obtain ⟨t,ht,hv⟩ := ih
        exact ⟨f t,hf ht,by omega⟩
    obtain ⟨t,_,ht⟩ := H r
    omega
  · have H (m : ℕ) : ∃ t, t < f t ∧ m ≤ (t:Fin r).val := by
      induction m with
      | zero => exact ⟨i,h,by omega⟩
      | succ m ih =>
        obtain ⟨t,ht,hv⟩ := ih
        exact ⟨f t,hf ht,by omega⟩
    obtain ⟨t,_,ht⟩ := H r
    omega

lemma sorted_collapse (len : Fin r → ℕ) (i : Fin r) (size : n+1=r+len i)
    (positive : ∀ t, 0 < len t) (a : Fin r → Fin n) (I : Fin r) (ha : I.val = (a i).val)
    (σ : P r) (order : ∀ t u, σ t < σ u → (a t).val+len t ≤ (a u).val) :
    ∀ t, collapse size (positive i) I (a t) = σ t := by
  let f := fun y => collapse size (positive i) I (a (σ.symm y))
  have mono : StrictMono f := by
    intro x y h
    let t := σ.symm x
    let u := σ.symm y
    have htu : σ t < σ u := by simpa [t,u]
    have h₁ := order t u htu
    have ht := positive t
    change pin I.val (len i) (a t).val < pin I.val (len i) (a u).val
    rcases lt_trichotomy (σ t) (σ i) with hl|hl|hl
    · have h₂ := order t i hl
      have h₃ := positive i
      unfold pin
      split_ifs <;> omega
    · have he := σ.injective hl
      rw [he] at h₁ ⊢
      have h₃ := positive i
      unfold pin
      split_ifs <;> omega
    · have h₂ := order i t hl
      have h₃ := positive i
      unfold pin
      split_ifs <;> omega
  intro t
  simpa [f] using strict_fixed f mono (σ t)

lemma two_lengths (hr : 4 ≤ r) (len : Fin r → ℕ) (ht : ∑ x, len x = n)
    (hp : ∀ x, 0 < len x) (i t : Fin r) (hi : t ≠ i) : len i+len t+2 ≤ n := by
  have hi₀ := i.isLt
  have he := add_sum_erase univ len (mem_univ i)
  have ht' := add_sum_erase (univ.erase i) len (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have hh : ∑ x ∈ (univ.erase i).erase t, 1 ≤ ∑ x ∈ (univ.erase i).erase t, len x :=
    sum_le_sum (fun x _ => hp x)
  rw [sum_const, smul_eq_mul,mul_one,card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  omega

lemma singleton_length (len : Fin r → ℕ) (ht : ∑ x, len x = n)
    (hp : ∀ x, 0 < len x) (i : Fin r) (h : ¬∃ t, t ≠ i ∧ 1 < len t) :
    n+1=r+len i := by
  have hi₀ := i.isLt
  have he := add_sum_erase univ len (mem_univ i)
  have hh : ∑ x ∈ univ.erase i, len x = ∑ _x ∈ univ.erase i, 1 := by
    apply sum_congr rfl
    intro x hx
    have := hp x
    by_contra hl
    exact h ⟨x,(mem_erase.mp hx).1,by omega⟩
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  omega

lemma own_band (π : P n) {k a b : ℕ} (ha : a+k ≤ n) (hb : b+k ≤ n) (β : P k)
    (h : ∀ t : Fin k, ∀ h : a+t.val < n, (π ⟨a+t.val,h⟩).val=b+(β t).val) :
    band π a b k := by
  intro x
  constructor
  · rintro ⟨h₁,h₂⟩
    let t : Fin k := ⟨x.val-a,by omega⟩
    have h₃ : a+t.val < n := by omega
    have he : (⟨a+t.val,h₃⟩ : Fin n) = x := Fin.ext (show a+(x.val-a)=x.val by omega)
    have hh := h t h₃
    rw [he] at hh
    omega
  · rintro ⟨h₁,h₂⟩
    obtain ⟨t,ht⟩ := β.surjective ⟨(π x).val-b,by omega⟩
    have he : (π ⟨a+t.val,by omega⟩).val = (π x).val := by rw [h,ht]; simp;omega
    have he' : a+t.val = x.val := congrArg Fin.val (π.injective (Fin.ext he))
    omega
end
end Blockwise

