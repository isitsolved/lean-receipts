import RollerCoaster.Defs

/-!
# `tDef` as a weighted count of turning triples
-/

namespace RC

open Finset

/-- Number of interior positions of a list at which the direction changes. -/
def turns : List ℤ → ℕ
  | a :: b :: c :: r => X a b c + turns (b :: c :: r)
  | _ => 0

theorem runs_pair (r : List ℤ) : ∀ a b : ℤ,
    runsAux true (some (decide (a < b))) (b :: r)
      + runsAux false (some (decide (a < b))) (b :: r) = turns (a :: b :: r) := by
  induction r with
  | nil => intro a b; simp [runsAux, turns]
  | cons c r ih =>
    intro a b
    have h := ih b c
    simp only [runsAux, turns]
    rw [← h]
    unfold X
    cases h1 : decide (a < b) <;> cases h2 : decide (b < c) <;> simp <;> omega

theorem idRuns_long : ∀ τ : List ℤ, 2 ≤ τ.length → idRuns τ = 1 + turns τ
  | [], h => by simp at h
  | [_], h => by simp at h
  | a :: b :: r, _ => by
    unfold idRuns incRuns decRuns
    simp only [runsAux]
    rw [← runs_pair]
    cases h1 : decide (a < b) <;> simp <;> omega

theorem turns_short : ∀ τ : List ℤ, τ.length < 3 → turns τ = 0
  | [], _ => by simp [turns]
  | [_], _ => by simp [turns]
  | [_, _], _ => by simp [turns]
  | _ :: _ :: _ :: _, h => by simp at h; omega

theorem filter_sum (L : List (List ℤ)) :
    ((L.filter (fun τ => decide (3 ≤ τ.length))).map idRuns).sum
        + (L.map (fun τ => if τ.length < 3 then 1 else 0)).sum
      = L.length + (L.map turns).sum := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    by_cases h : 3 ≤ τ.length
    · have h' : ¬ τ.length < 3 := by omega
      simp only [List.filter_cons, h, decide_true, if_true, List.map_cons, List.sum_cons, h',
        if_false, List.length_cons]
      rw [idRuns_long τ (by omega)]
      omega
    · have h' : τ.length < 3 := by omega
      simp only [List.filter_cons, h, decide_false, List.map_cons, List.sum_cons, h',
        if_true, List.length_cons, turns_short τ h']
      simp only [Bool.false_eq_true, if_false]
      omega

theorem count_len (l : List ℤ) : ∀ k : ℕ,
    ((l.sublists').map (fun τ => if τ.length = k then 1 else 0)).sum = l.length.choose k := by
  induction l with
  | nil => intro k; cases k <;> simp
  | cons a l ih =>
    intro k
    simp only [List.sublists'_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.length_cons]
    cases k with
    | zero => rw [ih 0]; simp
    | succ k =>
      simp only [Nat.add_right_cancel_iff]
      rw [ih, ih, Nat.choose_succ_succ]; ring

theorem count_short (l : List ℤ) :
    ((l.sublists').map (fun τ => if τ.length < 3 then 1 else 0)).sum
      = 1 + l.length + l.length.choose 2 := by
  have h : (fun τ : List ℤ => if τ.length < 3 then 1 else 0)
      = fun τ => ((if τ.length = 0 then 1 else 0) + (if τ.length = 1 then 1 else 0))
          + (if τ.length = 2 then 1 else 0) := by
    funext τ
    split_ifs <;> omega
  rw [h, List.sum_map_add, List.sum_map_add, count_len, count_len, count_len]
  simp

/-! ### sums of `turns` over sublists -/

def S (l : List ℤ) : ℕ := ((l.sublists').map turns).sum
def S1 (a : ℤ) (l : List ℤ) : ℕ := ((l.sublists').map (fun τ => turns (a :: τ))).sum
def S2 (a b : ℤ) (l : List ℤ) : ℕ := ((l.sublists').map (fun τ => turns (a :: b :: τ))).sum

theorem S_cons (a : ℤ) (l : List ℤ) : S (a :: l) = S l + S1 a l := by
  simp [S, S1, List.sublists'_cons, Function.comp_def]

theorem S1_cons (a b : ℤ) (l : List ℤ) : S1 a (b :: l) = S1 a l + S2 a b l := by
  simp [S1, S2, List.sublists'_cons, Function.comp_def]

theorem S2_cons (a b c : ℤ) (l : List ℤ) :
    S2 a b (c :: l) = S2 a b l + (2 ^ l.length * X a b c + S2 b c l) := by
  simp [S2, List.sublists'_cons, Function.comp_def, turns, List.sum_map_add]

/-! ### weighted sums over index ranges -/

def wA (x y : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  ∑ k ∈ range n, 2 ^ (n - 1 - k) * X x y (f k)

def wB (x : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  ∑ k ∈ range n, 2 ^ (n - 1 - k) * ∑ j ∈ range k, X x (f j) (f k)

def wC (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  ∑ k ∈ range n, 2 ^ (n - 1 - k) * ∑ j ∈ range k, ∑ i ∈ range j, 2 ^ i * X (f i) (f j) (f k)

theorem W_eq_wC (f : ℕ → ℤ) (n : ℕ) : W f 0 0 n = wC f n := by
  simp [W, wC]

theorem wA_succ (x y : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    wA x y f (n + 1) = 2 ^ n * X x y (f 0) + wA x y (fun i => f (i + 1)) n := by
  simp only [wA]
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega]

theorem wB_succ (x : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    wB x f (n + 1) = wA x (f 0) (fun i => f (i + 1)) n + wB x (fun i => f (i + 1)) n := by
  simp only [wA, wB]
  rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
  simp only [range_zero, sum_empty, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_range_succ', show n + 1 - 1 - (k + 1) = n - 1 - k by omega]
  ring

theorem wC_succ (f : ℕ → ℤ) (n : ℕ) :
    wC f (n + 1) = wB (f 0) (fun i => f (i + 1)) n + 2 * wC (fun i => f (i + 1)) n := by
  simp only [wB, wC]
  rw [Finset.sum_range_succ']
  simp only [range_zero, sum_empty, mul_zero, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_range_succ', show n + 1 - 1 - (k + 1) = n - 1 - k by omega]
  simp only [range_zero, sum_empty, add_zero]
  have inner : ∑ j ∈ range k, ∑ i ∈ range (j + 1), 2 ^ i * X (f i) (f (j + 1)) (f (k + 1))
      = ∑ j ∈ range k, X (f 0) (f (j + 1)) (f (k + 1))
        + 2 * ∑ j ∈ range k, ∑ i ∈ range j,
            2 ^ i * X (f (i + 1)) (f (j + 1)) (f (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      ring
  rw [inner]
  ring

/-! ### linking the two -/

def gd (l : List ℤ) : ℕ → ℤ := fun i => l.getD i 0

theorem gd_cons (a : ℤ) (l : List ℤ) : (fun i => gd (a :: l) (i + 1)) = gd l := by
  funext i; simp [gd]

theorem gd_zero (a : ℤ) (l : List ℤ) : gd (a :: l) 0 = a := by simp [gd]

theorem S2_eq (l : List ℤ) : ∀ a b : ℤ, S2 a b l = wA a b (gd l) l.length + S1 b l := by
  induction l with
  | nil => intro a b; simp [S2, S1, wA, turns]
  | cons c l ih =>
    intro a b
    rw [S2_cons, S1_cons, ih, List.length_cons, wA_succ, gd_cons, gd_zero]
    ring

theorem S1_eq (l : List ℤ) : ∀ a : ℤ, S1 a l = wB a (gd l) l.length + S l := by
  induction l with
  | nil => intro a; simp [S, S1, wB, turns]
  | cons b l ih =>
    intro a
    rw [S1_cons, S_cons, ih, S2_eq, List.length_cons, wB_succ, gd_cons, gd_zero]
    ring

theorem S_eq (l : List ℤ) : S l = wC (gd l) l.length := by
  induction l with
  | nil => simp [S, wC, turns]
  | cons a l ih =>
    rw [S_cons, S1_eq, ih, List.length_cons, wC_succ, gd_cons, gd_zero]
    ring

theorem tDef_eq (l : List ℤ) :
    tDef l + l.length + l.length.choose 2 + 1
      = 2 ^ l.length + W (fun i => l.getD i 0) 0 0 l.length := by
  have h1 := filter_sum l.sublists
  have hp := List.sublists_perm_sublists' l
  rw [(hp.map _).sum_eq, (hp.map turns).sum_eq, count_short, List.length_sublists] at h1
  have h2 : W (fun i => l.getD i 0) 0 0 l.length = S l := by
    rw [W_eq_wC, S_eq]; rfl
  rw [h2]
  unfold tDef
  unfold S
  omega

end RC

