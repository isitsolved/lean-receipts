import A49.PureSupport

/-!
# Support of arbitrary rank-25 error-detecting codes

We keep the ambient basis fixed throughout. The result only uses the
detection equations in that basis.
-/

noncomputable section
namespace A49
open OqpA49 Matrix Cube Finset
variable {P : Op 7} {F : Finset (Bits 7)}

def preferred (P : Op 7) (i : Fin 7) : Bool := decide (response P 25 i 2 < 0)

open scoped ComplexOrder

/-- A string is occupied if it has nonzero probability for the normalized code projector. -/
def occupied (P : Op 7) : Finset (Bits 7) := univ.filter fun x => P x x ≠ 0

lemma unoccupied {K : ℕ} (hp : IsQuantumCode 7 K P) :
    ∀ x ∉ occupied P, ∀ y, P x y = 0 := by
  intro x hx y
  have h : P x x = 0 := by simpa [occupied] using hx
  have hz : (P * Pᴴ) x x = 0 := by rw [hp.hermitian.eq, hp.idempotent, h]
  exact congr_fun (dotProduct_self_star_eq_zero (v := P x) |>.mp hz) y

lemma pair_count (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (hz : ∀ i, response P 25 i 2 ≠ 0) (i j : Fin 7) :
    25 ≤ (F.filter fun x => x i = preferred P i ∧ x j = preferred P j).card := by
  let a (k) := signBit (preferred P k)
  let u (k) := a k * response P 25 k 2
  have hu (k) : 0 < u k := by
    rcases lt_or_gt_of_ne (hz k) with hn|hn
    · simp [u,a,preferred,hn,signBit]
    · simpa [u,a,preferred,not_lt.mpr hn.le,signBit] using hn
  let d (x : Bits 7) := a i * signBit (x i) + a j * signBit (x j)
  have he : diagonal (fun x => (d x : ℂ)) =
      (a i : ℂ) • gate i 3 + (a j : ℂ) • gate j 3 := by
    ext x y
    by_cases h : x = y
    · subst y; simp [gate_z,d]
    · simp [gate_z,h]
  have hz' (k : Fin 7) : P * gate k 3 * P = (response P 25 k 2 : ℂ) • P :=
    (code_detects (n := 6) hp (by decide) k).compression 2
  have hc : P * diagonal (fun x => (d x : ℂ)) * P = ((u i + u j : ℝ) : ℂ) • P := by
    rw [he,mul_add,add_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul,hz',smul_smul,← add_smul,u,
      Complex.ofReal_add, Complex.ofReal_mul]
  have h := diagonal_test hp.idempotent hp.hermitian F hF d _ (add_pos (hu i) (hu j)) hc
  rw [rank_25 hp] at h
  apply h.trans
  apply card_le_card
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h1,?_⟩
  unfold d a at h2
  have aux (a b c d : Bool) (h : 0 < signBit c * signBit a + signBit d * signBit b) :
      a = c ∧ b = d := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [signBit] at h <;> simp
  exact aux _ _ _ _ h2

def matchingBits (z x : Bits 7) : Finset (Fin 7) := univ.filter fun i => x i = z i

lemma match_count (z x : Bits 7) : (matchingBits z x).card + dist z x = 7 := by
  rw [matchingBits,card_filter,Cube.dist,← sum_add_distrib]
  calc
    _ = ∑ _i : Fin 7, 1 := sum_congr rfl fun i _ => by
      by_cases he : x i = z i
      · simp [he]
      · simp [he, Ne.symm he]
    _ = _ := by simp

lemma double_count (z : Bits 7)
    (hpairs : ∀ i j, 25 ≤ (F.filter fun x => x i = z i ∧ x j = z j).card) :
    1050 ≤ ∑ x ∈ F, (matchingBits z x).card * ((matchingBits z x).card - 1) := by
  let good (i j : Fin 7) (x : Bits 7) : ℕ :=
    if x i = z i ∧ x j = z j then 1 else 0
  have h (i : Fin 7) :
      150 ≤ ∑ j ∈ univ.erase i, ∑ x ∈ F, good i j x := by
    calc
      _ = ∑ _j ∈ univ.erase i, 25 := by simp
      _ ≤ _ := sum_le_sum fun j _ => by
        have hj := hpairs i j
        rw [card_filter] at hj
        exact hj
  have ht := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  have he (i : Fin 7) :
      (∑ j ∈ univ.erase i, ∑ x ∈ F, good i j x) =
        ∑ x ∈ F, if i ∈ matchingBits z x then (matchingBits z x).card - 1 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases hi : i ∈ matchingBits z x
    · have h1 := (mem_filter.mp hi).2
      have he : (univ.erase i).filter (fun j => x j = z j) = (matchingBits z x).erase i := by
        ext j; simp [matchingBits]
      simp only [good,h1,true_and,← sum_filter,sum_const,he,card_erase_of_mem hi,
        smul_eq_mul,mul_one,if_pos hi]
    · have h1 : x i ≠ z i := by simpa [matchingBits] using hi
      simp [good,hi,h1]
  simp_rw [he] at ht
  rw [sum_comm] at ht
  simpa [← sum_filter, sum_const, smul_eq_mul] using ht

def surplus (k : ℕ) : ℕ :=
  (if k = 0 then 30 else 0) + (if k = 1 then 18 else 0) + (if k = 2 then 8 else 0)

lemma surplus_bound (z : Bits 7) :
    (∑ x ∈ F, surplus (dist z x)) ≤ 324 := by
  have h : (∑ x, surplus (dist z x)) = 324 := by
    simp only [surplus, sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
    change (layer z 0).card * 30 + (layer z 1).card * 18 + (layer z 2).card * 8 = 324
    rw [layer_count,layer_count,layer_count]
    decide
  rw [← h]
  exact sum_le_sum_of_subset (subset_univ _)

theorem biased_support (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (hpos : ¬ ∀ i, response P 25 i = 0) : 73 ≤ F.card := by
  by_contra! hs
  have hd := small_diagonal hp hF (by omega)
  have hz : ∀ i, response P 25 i 2 ≠ 0 := by
    intro i hi
    apply hpos
    intro j
    have hh := uniform_twenty_five hp i j
    change (∑ p, (response P 25 i p)^2) = ∑ p, (response P 25 j p)^2 at hh
    rw [Fin.sum_univ_three,Fin.sum_univ_three,(hd i).1,(hd i).2,(hd j).1,(hd j).2,hi] at hh
    have hj : response P 25 j 2 = 0 := by nlinarith
    funext p
    fin_cases p
    · exact (hd j).1
    · exact (hd j).2
    · exact hj
  let z := preferred P
  have h1 := double_count z (pair_count hp hF hz)
  let w (i) := -signBit (z i)
  have hs1 := score_test hp F hF w (by intro i; cases h : z i <;> norm_num [w,signBit,h])
  have h2 : 25 ≤ (F.filter fun x => 4 ≤ dist z x).card := by
    apply hs1.trans
    apply card_le_card
    intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h,?_⟩
    have ht := score_dist z x
    simp only [score,w,neg_mul,sum_neg_distrib] at hx ht
    by_contra! hlt
    have hle : (dist z x : ℝ) ≤ 3 := by exact_mod_cast (show dist z x ≤ 3 by omega)
    linarith
  have h3 (x : Bits 7) :
      (matchingBits z x).card * ((matchingBits z x).card - 1) + 6 * (if 4 ≤ dist z x then 1 else 0) ≤
      12 + surplus (dist z x) := by
    have h := match_count z x
    generalize (matchingBits z x).card = a at h ⊢
    generalize dist z x = k at h ⊢
    have hk : k ≤ 7 := by omega
    have ha : a = 7 - k := by omega
    rw [ha]
    interval_cases k <;> decide
  have ht := sum_le_sum (s := F) fun x _ => h3 x
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
    smul_eq_mul,smul_eq_mul] at ht
  have h4 := surplus_bound (F := F) z
  omega

/-- At least 71 of 128 basis states have a nonzero projection into the code. -/
theorem support_size (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0) :
    71 ≤ F.card := by
  by_cases h : ∀ i, response P 25 i = 0
  · exact pure_support hp h hF
  · exact le_trans (by decide) (biased_support hp hF h)

/-- At least 14 occupied endpoints, hence at least seven pairs,
along each single-bit direction. -/
theorem every_direction (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (i : Fin 7) : 14 ≤ (F ∩ F.image (toggle i)).card := by
  have ht := support_size hp hF
  have hu := card_union_add_card_inter F (F.image (toggle i))
  rw [card_image_of_injective _ (toggle_inj _)] at hu
  have hb := card_le_univ (F ∪ F.image (toggle i))
  have hc : Fintype.card (Bits 7) = 128 := by simp [Bits]
  omega

theorem occupied_bounds (hp : IsQuantumCode 7 25 P) :
    71 ≤ (occupied P).card ∧
    ((¬ ∀ i, response P 25 i = 0) → 73 ≤ (occupied P).card) ∧
    ∀ i : Fin 7, 14 ≤ (occupied P ∩ (occupied P).image (toggle i)).card :=
  ⟨support_size hp (unoccupied hp), biased_support hp (unoccupied hp),
   every_direction hp (unoccupied hp)⟩

end A49
end
