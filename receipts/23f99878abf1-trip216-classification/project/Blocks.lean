import Bellman
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
namespace Trip.A488
def cone (v : P) := v.2 ≤ v.1 ∧ v.1 ≤ 2*v.2
def D (v : P) := A (B v)
def X (v : P) := A (B (B v))
def E (v : P) := A (B (B (B v)))
def T (t : Nat) (v : P) := t*v.1+v.2
theorem cd (v : P) : cone (D v) := by simp [cone,D,A,B]; omega
theorem cx (v : P) : cone (X v) := by simp [cone,X,A,B]; omega
theorem ce (v : P) : cone (E v) := by simp [cone,E,A,B]; omega

inductive Score : Nat → P → Nat → Prop
 | stop {v : P} {t : Nat} : 2 ≤ t → t ≤ 4 → Score t v (T t v)
 | d {v : P} {n m : Nat} : Score n (D v) m → Score (n+3) v m
 | x {v : P} {n m : Nat} : Score n (X v) m → Score (n+4) v m
 | e {v : P} {n m : Nat} : Score n (E v) m → Score (n+5) v m

theorem hB (n : Nat) (v : P) : H n (B v) ≤ H (n+1) v := by
  cases n with
  | zero => rw [zero,one]; simp [B]
  | succ n => rw [split]; exact Nat.le_max_left _ _
theorem hA (n : Nat) (v : P) : H n (A v) ≤ H (n+2) v := by
  rw [split]; exact Nat.le_max_right _ _
theorem score_le {n m : Nat} {v : P} (h : Score n v m) : m ≤ H n v := by
  induction h with
  | @stop v t l u =>
    have H2 := hB 1 v
    have H3 := hB 2 v
    have H4 := hB 3 v
    have h' := hB 1 (B v)
    have h'' := hB 2 (B v)
    have h''' := hB 1 (B (B v))
    rw [one] at H2 h' h'''
    simp only [B,Nat.reduceAdd] at *
    rcases (show t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl <;> unfold T <;> omega
  | d _ ih => exact Nat.le_trans ih (Nat.le_trans (hA _ _) (hB _ _))
  | x _ ih => exact Nat.le_trans ih (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) (hB _ _)))
  | e _ ih => exact Nat.le_trans ih (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) (hB _ _))))

theorem reduce7 (k : Nat) (v : P) (h : cone v) :
    H (k+8) v ≤ max (H (k+5) (D v)) (max (H (k+4) (X v)) (H (k+3) (E v))) := by
  let m := max (H (k+5) (D v)) (max (H (k+4) (X v)) (H (k+3) (E v)))
  have d : H (k+5) (D v) ≤ m := Nat.le_max_left _ _
  have x : H (k+4) (X v) ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have e : H (k+3) (E v) ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  unfold cone at h
  change _ ≤ m
  rw [split]
  apply Nat.max_le.mpr
  constructor
  · rw [split]
    apply Nat.max_le.mpr
    constructor
    · rw [split]
      apply Nat.max_le.mpr
      constructor
      · rw [split]
        apply Nat.max_le.mpr
        constructor
        · rw [split]
          apply Nat.max_le.mpr
          constructor
          · rw [split]
            apply Nat.max_le.mpr
            constructor
            · rw [split]
              apply Nat.max_le.mpr
              constructor
              · exact Nat.le_trans (Hmono _ (w := (B (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) e))
              · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) e))
            · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B v)))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) x))
          · rw [split]
            apply Nat.max_le.mpr
            constructor
            · exact Nat.le_trans (Hmono _ (w := (B (A (B (A (B v)))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) d)))
            · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) e))
        · exact e
      · exact x
    · exact d
  · rw [split]
    apply Nat.max_le.mpr
    constructor
    · rw [split]
      apply Nat.max_le.mpr
      constructor
      · rw [split]
        apply Nat.max_le.mpr
        constructor
        · rw [split]
          apply Nat.max_le.mpr
          constructor
          · rw [split]
            apply Nat.max_le.mpr
            constructor
            · exact Nat.le_trans (Hmono _ (w := (B (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) e))
            · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) e))
          · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B v)))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) x))
        · rw [split]
          apply Nat.max_le.mpr
          constructor
          · exact Nat.le_trans (Hmono _ (w := (B (A (B (A (B v)))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) d)))
          · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) e))
      · rw [split]
        apply Nat.max_le.mpr
        constructor
        · rw [split]
          apply Nat.max_le.mpr
          constructor
          · exact Nat.le_trans (Hmono _ (w := (B (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) e))
          · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) e))
        · exact Nat.le_trans (Hmono _ (w := (A (A (B (B (B v)))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) e)
    · rw [split]
      apply Nat.max_le.mpr
      constructor
      · rw [split]
        apply Nat.max_le.mpr
        constructor
        · rw [split]
          apply Nat.max_le.mpr
          constructor
          · exact Nat.le_trans (Hmono _ (w := (B (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) e))
          · exact Nat.le_trans (Hmono _ (w := (A (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) (Nat.le_trans (hB _ _) e))
        · exact Nat.le_trans (Hmono _ (w := (A (A (B (B (B v)))))) (by simp only [A,B]; omega)) (Nat.le_trans (hA _ _) e)
      · rw [split]
        apply Nat.max_le.mpr
        constructor
        · exact Nat.le_trans (Hmono _ (w := (B (B (A (B (B (B v))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) e))
        · exact Nat.le_trans (Hmono _ (w := (B (B (B (A (B (B (B v)))))))) (by simp only [A,B]; omega)) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) (Nat.le_trans (hB _ _) e)))

theorem attain (n : Nat) (v : P) (h : cone v) (hn : 2 ≤ n) : Score n v (H n v) := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    by_cases large : 8 ≤ n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' large
      have l := reduce7 k v h
      have d : Score (k+8) v (H (k+5) (D v)) := .d (ih _ (by omega) _ (cd _) (by omega))
      have x : Score (k+8) v (H (k+4) (X v)) := .x (ih _ (by omega) _ (cx _) (by omega))
      have e : Score (k+8) v (H (k+3) (E v)) := .e (ih _ (by omega) _ (ce _) (by omega))
      have hd := score_le d
      have hx := score_le x
      have he := score_le e
      rcases (show H (k+8) v = H (k+5) (D v) ∨ H (k+8) v = H (k+4) (X v) ∨
          H (k+8) v = H (k+3) (E v) by omega) with a|a|a
      · rw [a]; exact d
      · rw [a]; exact x
      · rw [a]; exact e
    unfold cone at h
    rcases (show n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · have a : Score 2 v (T 2 v) := (.stop (by decide) (by decide))
      have b : H 2 v ≤ T 2 v := by
        simp only [split,one,zero,T,D,X,A,B,Nat.reduceAdd,Nat.max_le]
        repeat' first | constructor | omega
      rw [Nat.le_antisymm b (score_le a)]
      exact a
    · have a : Score 3 v (T 3 v) := (.stop (by decide) (by decide))
      have b : H 3 v ≤ T 3 v := by
        simp only [split,one,zero,T,D,X,A,B,Nat.reduceAdd,Nat.max_le]
        repeat' first | constructor | omega
      rw [Nat.le_antisymm b (score_le a)]
      exact a
    · have a : Score 4 v (T 4 v) := (.stop (by decide) (by decide))
      have b : H 4 v ≤ T 4 v := by
        simp only [split,one,zero,T,D,X,A,B,Nat.reduceAdd,Nat.max_le]
        repeat' first | constructor | omega
      rw [Nat.le_antisymm b (score_le a)]
      exact a
    · have a : Score 5 v (T 2 (D v)) := .d (.stop (by decide) (by decide))
      have b : H 5 v ≤ T 2 (D v) := by
        simp only [split,one,zero,T,D,X,A,B,Nat.reduceAdd,Nat.max_le]
        repeat' first | constructor | omega
      rw [Nat.le_antisymm b (score_le a)]
      exact a
    · have a : Score 6 v (T 2 (X v)) := .x (.stop (by decide) (by decide))
      have b : H 6 v ≤ T 2 (X v) := by
        simp only [split,one,zero,T,D,X,A,B,Nat.reduceAdd,Nat.max_le]
        repeat' first | constructor | omega
      rw [Nat.le_antisymm b (score_le a)]
      exact a
    · have a : Score 7 v (T 3 (X v)) := .x (.stop (by decide) (by decide))
      have b : H 7 v ≤ T 3 (X v) := by
        simp only [split,one,zero,T,D,X,A,B,Nat.reduceAdd,Nat.max_le]
        repeat' first | constructor | omega
      rw [Nat.le_antisymm b (score_le a)]
      exact a
#print axioms attain
end Trip.A488
