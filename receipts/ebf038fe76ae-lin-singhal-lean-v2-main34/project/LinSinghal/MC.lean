import LinSinghal.Facts
/-!
# The minimal-counterexample argument
-/
namespace LS

variable {d : Nat} {P : Nat → List Nat → Prop}

theorem sum_map_get_range : ∀ (l : List Nat) (k : Nat), l.length ≤ k →
    ((List.range k).map (get l)).sum = l.sum := by
  intro l
  induction l with
  | nil =>
    intro k _
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append_nat]; simp [ih (by simp)]
  | cons x xs ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
    have : (get (x :: xs) ∘ Nat.succ) = get xs := by funext i; simp
    rw [this, ih k' (by simp at hk; omega)]
    simp

theorem sumTo_eq_total {a : List Nat} (h : (strip a).length ≤ d + 1) : sumTo a d = total a := by
  rw [← sumTo_congr (get_strip a), ← total_strip]
  exact sum_map_get_range _ _ h

theorem sumTo_congr_le {a b : List Nat} (h : ∀ i, i ≤ d → get a i = get b i) :
    sumTo a d = sumTo b d := by
  unfold sumTo; congr 1; apply List.map_congr_left
  intro i hi; exact h i (by simp at hi; omega)

theorem sum_set_pred : ∀ (l : List Nat) (i : Nat), i < l.length → 1 ≤ get l i →
    (l.set i (get l i - 1)).sum + 1 = l.sum := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i hi hg
    cases i with
    | zero => simp at hg ⊢; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, get_cons_succ] at hg ⊢
      have := ih i (by simp at hi; omega) hg
      omega

theorem get_set_ne (l : List Nat) {i j : Nat} (v : Nat) (h : i ≠ j) : get (l.set i v) j = get l j := by
  simp [get, List.getD_eq_getElem?_getD, h]

theorem total_decTop {a : List Nat} (hne : strip a ≠ []) : total (decTop a) + 1 = total a := by
  have hl : 0 < (strip a).length := List.length_pos_iff.mpr hne
  have hnz := strip_last_ne_zero a hne
  rw [← total_strip a]
  exact sum_set_pred _ _ (by omega) (by omega)

theorem sumTo_decTop {a : List Nat} (hd : d + 1 < (strip a).length) : sumTo (decTop a) d = sumTo a d := by
  rw [← sumTo_congr (get_strip a)]
  apply sumTo_congr_le
  intro i hi
  exact get_set_ne _ _ (by omega)

theorem exists_of_all_false {l : List (List Nat)} {f : List Nat → Bool} (h : l.all f = false) :
    ∃ x ∈ l, f x = false := by
  apply Classical.byContradiction
  intro hc
  have : l.all f = true := List.all_eq_true.mpr fun x hx => by
    cases hfx : f x with
    | true => rfl
    | false => exact absurd ⟨x, hx, hfx⟩ hc
  rw [this] at h; exact Bool.noConfusion h

theorem total_pos (F : Facts d P) {m : Nat} {a : List Nat} (h : P m a) : 1 ≤ total a := by
  rw [← total_strip]
  have hne := ne_nil_of_P F h
  have h0 : get (strip a) 0 = 1 := by rw [get_strip]; exact F.head h
  cases hs : strip a with
  | nil => exact absurd hs hne
  | cons x xs => rw [hs] at h0; simp [total] at h0 ⊢; omega

/-- Certificates with the minimal-counterexample test: every candidate passing `chk` satisfies the
bound or cannot be a counterexample of least length. -/
theorem bound_of_cert_mc (F : Facts d P) {extra : Nat → List Nat → Bool}
    (hx : ∀ {m a}, P m a → get a 1 = m → extra m (strip a) = true) {m fuel : Nat}
    (cert : (seqs d m (ciHF (List.replicate m d))).all
      (fun a => !chk extra d (fuel+1) true m a || boundB m d a || !mcPossible m d a) = true)
    (hle : ∀ L, L ≤ d ^ m → cOf m d L ≤ L)
    (hstep : ∀ L, 1 ≤ L → L ≤ d ^ m → cOf m d L ≤ cOf m d (L-1) + 1 ∧
        (cOf m d L = cOf m d (L-1) + 1 → (decide (d ^ m ≤ L - 1) || decide (digitSum d (L - 1) ≤ d)) = true)) :
    ∀ {a}, P m a → boundB m d a = true := by
  suffices H : ∀ n a, total a < n → P m a → boundB m d a = true by
    intro a h; exact H _ a (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro a ha; omega
  | succ n ih =>
    intro a ha h
    cases hb : boundB m d a with
    | true => rfl
    | false =>
    exfalso
    have hbl : sumTo a d < cOf m d (total a) := by
      simp only [boundB, decide_eq_false_iff_not, Nat.not_le] at hb; exact hb
    have hL := F.len h
    have h1 := total_pos F h
    -- a counterexample of least length is tight
    have hkey : sumTo a d + 1 = cOf m d (total a) ∧
        (decide (d ^ m ≤ total a - 1) || decide (digitSum d (total a - 1) ≤ d)) = true := by
      have hne := ne_nil_of_P F h
      by_cases hsmall : (strip a).length ≤ d + 1
      · have := hle _ hL
        rw [sumTo_eq_total hsmall] at hbl
        omega
      · have hsoc := F.socle h (by omega)
        have hdt := total_decTop hne
        have hst := sumTo_decTop (d := d) (a := a) (by omega)
        have hprev := ih (decTop a) (by omega) hsoc
        simp only [boundB, decide_eq_true_eq] at hprev
        rw [hst] at hprev
        have hs := hstep (total a) h1 hL
        have e1 : total (decTop a) = total a - 1 := by omega
        rw [e1] at hprev
        have heq : cOf m d (total a) = cOf m d (total a - 1) + 1 := by omega
        exact ⟨by omega, hs.2 heq⟩
    have hmem := pad_mem_seqs F h
    have hc := List.all_eq_true.mp cert _ hmem
    have hchk : chk extra d (fuel+1) true m (pad (strip a) (ciHF (List.replicate m d)).length) = true := by
      rw [← chk_strip, strip_pad, strip_strip]
      exact chk_of_P F hx _ _ _ _ (F.stripP h)
    rw [hchk, boundB_pad, boundB_strip, hb] at hc
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hc
    rw [← mcPossible_strip, strip_pad, mcPossible_strip, mcPossible_strip] at hc
    simp only [mcPossible, Bool.and_eq_false_iff] at hc
    rw [sumTo_congr (get_strip a), total_strip] at hc
    rcases hc with (htight | hadm) | hlinks
    · simp only [beq_eq_false_iff_ne] at htight; exact htight hkey.1
    · rw [hkey.2] at hadm; exact Bool.noConfusion hadm
    · -- a shorter link violating the bound contradicts minimality
      obtain ⟨ap0, hap, hf⟩ := exists_of_all_false hlinks
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, Nat.not_le] at hf
      obtain ⟨⟨hlen2, hshort⟩, hbad⟩ := hf
      have hne : strip ap0 ≠ [] := by intro hs; rw [hs] at hlen2; simp at hlen2
      -- a stripped list with at most one entry satisfies the bound, so `a` has at least two
      have big : 2 ≤ (strip a).length := by
        apply Nat.le_of_not_lt
        intro hsmall
        have := hle _ hL
        rw [sumTo_eq_total (by omega)] at hbl
        omega
      have hp := F.links h big ap0 hap hne
      rw [total_strip] at hshort
      have := ih ap0 (by omega) hp
      rw [boundB_strip, this] at hbad
      exact Bool.noConfusion hbad

end LS
