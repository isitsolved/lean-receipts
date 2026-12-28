import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interval estimates for the nonsimple blockwise-simple permutations. -/
open Finset Filter
noncomputable section
namespace Blockwise

abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def window {n k : ℕ} (h : k ≤ n) (a : Fin (n-k+1)) : Finset (Fin n) :=
  univ.map (⟨fun i : Fin k => ⟨a.val+i.val, by omega⟩,
    fun i j hij => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩ : Fin k ↪ Fin n)

@[simp] lemma card_window {n k : ℕ} (h : k ≤ n) (a : Fin (n-k+1)) :
    (window h a).card = k := by simp [window]

def hits {n : ℕ} (s t : Finset (Fin n)) : Finset (P n) :=
  univ.filter (fun π : P n => s.image π = t)

theorem uniform {n k : ℕ} (s t : Finset (Fin n)) (ht : t.card = k) :
    n.choose k * (hits s t).card ≤ n.factorial := by
  classical
  let C := powersetCard k (univ : Finset (Fin n))
  have ex (u : ↥C) : Nonempty (↥t ≃ ↥u.val) := by
    apply Fintype.card_eq.mp
    have h := (mem_powersetCard.mp u.property).2
    simpa using ht.trans h.symm
  let f (u : ↥C) : P n := (Classical.choice (ex u)).extendSubtype
  have im (u : ↥C) : t.image (f u) = u.val := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact Equiv.extendSubtype_mem (Classical.choice (ex u)) x hx
    · rw [card_image_of_injective _ (f u).injective, ht, (mem_powersetCard.mp u.property).2]
  let g : ↥C × ↥(hits s t) → P n := fun z => z.2.val.trans (f z.1)
  have gg (z : ↥C × ↥(hits s t)) : s.image (g z) = z.1.val := by
    change s.image ((f z.1) ∘ z.2.val) = _
    rw [← image_image, (mem_filter.mp z.2.property).2, im]
  have inj : Function.Injective g := by
    rintro ⟨u,x⟩ ⟨v,y⟩ he
    have huv : u = v := Subtype.ext (by rw [← show s.image (g (u,x)) = u.val from gg _, he, gg])
    subst v
    congr 1
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact (f u).injective (Equiv.congr_fun he i)
  have bound := Fintype.card_le_of_injective g inj
  simpa [C, P, Fintype.card_perm, card_powersetCard] using bound

def intervals (n k : ℕ) : Finset (P n) :=
  if h : k ≤ n then
    univ.biUnion fun i : Fin (n-k+1) =>
      univ.biUnion fun j : Fin (n-k+1) => hits (window h i) (window h j)
  else ∅

lemma union_mul {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (c r : ℕ) (hf : ∀ i ∈ s, c * (f i).card ≤ r) :
    c * (s.biUnion f).card ≤ s.card * r := by
  apply (Nat.mul_le_mul_left c card_biUnion_le).trans
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hf).trans_eq (by simp)

theorem interval_bound {n k : ℕ} (h : k ≤ n) :
    n.choose k * (intervals n k).card ≤ (n-k+1)^2 * n.factorial := by
  rw [intervals, dif_pos h, sq, mul_assoc]
  conv_rhs => lhs; rw [← Fintype.card_fin (n-k+1), ← Finset.card_univ]
  apply union_mul
  intro i _
  conv_rhs => lhs; rw [← Fintype.card_fin (n-k+1), ← Finset.card_univ]
  apply union_mul
  intro j _
  exact uniform _ _ (card_window _ _)

theorem mono_choose {n k r : ℕ} (hr : r ≤ k) (hk : k ≤ n-r) :
    n.choose r ≤ n.choose k := by
  have hf (t : ℕ) (h : r ≤ t) (ht : t ≤ n/2) : n.choose r ≤ n.choose t := by
    induction h with
    | refl => exact le_rfl
    | @step t _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : k ≤ n/2
  · exact hf _ hr h
  · rw [← Nat.choose_symm (show k ≤ n by omega)]
    exact hf _ (by omega) (by omega)

lemma bin_lower {r n : ℕ} (hn : 2*r ≤ n) :
    n^r ≤ (2^r * r.factorial) * n.choose r := by
  calc
    n^r ≤ (2*(n+1-r))^r := Nat.pow_le_pow_left (by omega) r
    _ = 2^r * (n+1-r)^r := by rw [mul_pow]
    _ ≤ 2^r * n.descFactorial r :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

lemma power_bound {r k n : ℕ} (hn : 2*r ≤ n) (hr : r ≤ k) (hk : k ≤ n-r) :
    n^r * (intervals n k).card ≤ (2^r * r.factorial) * ((n-k+1)^2 * n.factorial) := by
  calc
    _ ≤ ((2^r * r.factorial) * n.choose k) * (intervals n k).card :=
      Nat.mul_le_mul_right _ ((bin_lower hn).trans (Nat.mul_le_mul_left _ (mono_choose hr hk)))
    _ ≤ _ := by
      rw [mul_assoc (2^r * r.factorial)]
      exact Nat.mul_le_mul_left _ (interval_bound (by omega))

lemma cancel_bound {n k r : ℕ} (hn : 2*r ≤ n) (hp : 0 < n) (hr : r ≤ k)
    (hk : k ≤ n-r) (s : ℕ) (hs : r = s+2) :
    n^s * (intervals n k).card ≤ (2^r * r.factorial) * n.factorial := by
  have h := power_bound hn hr hk
  have h' : (n-k+1)^2 ≤ n^2 := Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = n^r * (intervals n k).card := by rw [← mul_assoc, ← pow_add, show 2+s=r by omega]
    _ ≤ _ := h
    _ ≤ (2^r * r.factorial) * (n^2 * n.factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h')
    _ = _ := by ring

def broad (n : ℕ) : Finset (P n) :=
  (Icc 4 (n-3)).biUnion (intervals n)

theorem broad_bound (n : ℕ) (hn : 10 ≤ n) :
    n^2 * (broad n).card ≤ 5376 * n.factorial := by
  let S := Icc 5 (n-5)
  let M := S.biUnion (intervals n)
  have hm : n^2 * M.card ≤ 3840 * n.factorial := by
    have u : n^3 * M.card ≤ S.card * (3840 * n.factorial) := by
      apply union_mul
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
      exact cancel_bound (r:=5) (by omega) (by omega) h₁ h₂ 3 rfl
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [← mul_assoc, ← pow_succ']
    exact u.trans (Nat.mul_le_mul_right _ (by simp [S,Nat.card_Icc];omega))
  have hb (k : ℕ) (h1 : 4 ≤ k) (h2 : k ≤ n-4) :
      n^2 * (intervals n k).card ≤ 384*n.factorial :=
    cancel_bound (r:=4) (by omega) (by omega) h1 h2 2 rfl
  have he : n^2 * (intervals n (n-3)).card ≤ 768*n.factorial := by
    have h := power_bound (n:=n) (r:=3) (k:=n-3) (by omega) (by omega) le_rfl
    rw [show n-(n-3)+1=4 by omega] at h
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0<n by omega) (show 2≤3 by decide))).trans
      (h.trans_eq (by norm_num [Nat.factorial];ring))
  have hsub : broad n ⊆ M ∪ intervals n 4 ∪ intervals n (n-4) ∪ intervals n (n-3) := by
    intro π hp
    obtain ⟨k,hk,hπ⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    simp only [mem_union]
    rcases (show (5 ≤ k ∧ k ≤ n-5) ∨ k=4 ∨ k=n-4 ∨ k=n-3 by omega) with h|rfl|rfl|rfl
    · exact .inl (.inl (.inl (mem_biUnion.mpr ⟨k,mem_Icc.mpr h,hπ⟩)))
    · exact .inl (.inl (.inr hπ))
    · exact .inl (.inr hπ)
    · exact .inr hπ
  have hj : (broad n).card ≤ M.card + (intervals n 4).card +
      (intervals n (n-4)).card + (intervals n (n-3)).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl))
  have H := Nat.mul_le_mul_left (n^2) hj
  simp only [Nat.mul_add] at H
  have h4 := hb 4 (by omega) (by omega)
  have h4' := hb (n-4) (by omega) (by omega)
  omega

/-- The standard inflation recursion, stated on ordered blocks of positions and values.
The all-singleton inflation is included by the simple constructor. -/
def Simple {n : ℕ} (π : P n) :=
  ∀ k, 2 ≤ k → k < n → π ∉ intervals n k

inductive BS : {n : ℕ} → P n → Prop
  | one (π : P 1) : BS π
  | simple {n : ℕ} (π : P n) (hn : 4 ≤ n) (h : Simple π) : BS π
  | inflate {n r : ℕ} (π : P n) (σ : P r) (hr : 4 ≤ r) (hs : Simple σ)
      (len : Fin r → ℕ) (total : ∑ i, len i = n)
      (positive : ∀ i, 0 < len i) (large : ∃ i, 1 < len i)
      (a b : ∀ i, Fin (n - len i + 1))
      (orderA : ∀ i j, i < j → (a i).val + len i ≤ (a j).val)
      (orderB : ∀ i j, σ i < σ j → (b i).val + len i ≤ (b j).val)
      (block : ∀ i, P (len i)) (hblock : ∀ i, BS (block i))
      (compat : ∀ i (j : Fin (len i)), ∀ h : (a i).val + j.val < n,
         (π ⟨(a i).val + j.val,h⟩).val = (b i).val + (block i j).val) : BS π

lemma lengths {n r : ℕ} (hr : 4 ≤ r) (len : Fin r → ℕ)
    (total : ∑ i, len i = n) (positive : ∀ i, 0 < len i) (i : Fin r) :
    len i + 3 ≤ n := by
  have h : ∑ j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, len j :=
    sum_le_sum (fun j _ => positive j)
  rw [sum_const, smul_eq_mul, mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  have hx := add_sum_erase univ len (mem_univ i)
  omega

theorem not_small {n : ℕ} {π : P n} (h : BS π) : n = 1 ∨ 4 ≤ n := by
  cases h with
  | one => left; rfl
  | simple _ h _ => exact .inr h
  | inflate _ _ hr _ len total hp large =>
    obtain ⟨i,hi⟩ := large
    have := lengths hr len total hp i
    omega

theorem excess_sub {n : ℕ} {π : P n} (h : BS π) (ns : ¬Simple π) : π ∈ broad n := by
  cases h with
  | one => exact (ns (fun k hk hk' => by omega)).elim
  | simple _ _ h => contradiction
  | @inflate n r π σ hr hs len total hp large a b _ _ block hblock compat =>
    obtain ⟨i,hi⟩ := large
    have hsiz := lengths hr len total hp i
    have hl := not_small (hblock i)
    have hn : len i ≤ n := by omega
    apply mem_biUnion.mpr
    refine ⟨len i,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [intervals, dif_pos hn]
    apply mem_biUnion.mpr
    refine ⟨a i,mem_univ _,mem_biUnion.mpr ⟨b i,mem_univ _,?_⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      refine mem_map.mpr ⟨block i j,mem_univ _,?_⟩
      apply Fin.ext
      exact (compat i j (by omega)).symm
    · rw [card_image_of_injective _ π.injective, card_window, card_window]

open scoped Classical
def event (n : ℕ) := univ.filter (fun π : P n => BS π ∧ ¬ Simple π)

def probability (n : ℕ) : ℝ := ((event n).card : ℝ) / n.factorial

theorem event_bound {n : ℕ} (hn : 10 ≤ n) :
    n^2 * (event n).card ≤ 5376*n.factorial := by
  have hsub : event n ⊆ broad n := by
    intro π h
    exact excess_sub (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans (broad_bound n hn)

theorem conjecture_7_1 : Tendsto probability atTop (nhds 0) := by
  have top : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (top.const_div_atTop 5376)
  · exact Eventually.of_forall fun n => by unfold probability; positivity
  · filter_upwards [eventually_ge_atTop 10] with n hn
    change (↑(event n).card : ℝ) / ↑n.factorial ≤ 5376/(n:ℝ)^2
    have hp : 0 < n := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ ((n : ℝ)^2)]
    exact_mod_cast event_bound hn

#print axioms conjecture_7_1
end Blockwise
