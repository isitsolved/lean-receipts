import Std

/-! Reconstruction by positive power sums over a field of arbitrary characteristic. -/
namespace TraceMoments
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K : Type} [Field K]

def moment (xs : List K) (j : Nat) : K := (xs.map (fun x => x ^ j)).sum

private def factors (x : K) : List K → K
  | [] => 1
  | y :: ys => (x - y) * factors x ys

private def test (j : Nat) (ys : List K) : List K → K
  | [] => 0
  | x :: xs => x ^ j * factors x ys + test j ys xs

private theorem raw (xs : List K) (j : Nat) : test j [] xs = moment xs j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [test, factors, Semiring.mul_one, ih]
    rfl

private theorem step (xs ys : List K) (y : K) (j : Nat) :
    test j (y :: ys) xs = test (j + 1) ys xs - y * test j ys xs := by
  induction xs with
  | nil => simp only [test]; grind
  | cons x xs ih =>
    simp only [test, factors, Semiring.pow_succ, ih]
    grind

-- Applying one factor uses two neighboring moments.
private theorem interpolate (xs zs ys : List K) (j : Nat)
    (h : ∀ i, j ≤ i → i ≤ j + ys.length → moment xs i = moment zs i) :
    test j ys xs = test j ys zs := by
  induction ys generalizing j with
  | nil => rw [raw, raw, h j (by omega) (by omega)]
  | cons y ys ih =>
    rw [List.length_cons] at h
    rw [step, step zs, ih (j+1) (by intro i hi hu; apply h <;> omega),
        ih j (by intro i hi hu; apply h <;> omega)]

private theorem vanishes (x : K) (ys : List K) (h : x ∈ ys) : factors x ys = 0 := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    rw [factors]
    rcases List.mem_cons.mp h with e|e
    · grind
    · rw [ih e, Semiring.mul_zero]

private theorem cancelFactor (x y b : K) (ne : x ≠ y) (e : (x-y)*b = 0) : b = 0 := by
  have inv := Field.mul_inv_cancel (a := x-y) (by grind)
  grind

private theorem isolated (x : K) (ys : List K) (h : x ∉ ys) (nz : x ≠ 0) :
    x * factors x ys ≠ 0 := by
  induction ys with
  | nil => rw [factors, Semiring.mul_one]; exact nz
  | cons y ys ih =>
    simp only [List.mem_cons, _root_.not_or] at h
    intro e
    rw [factors] at e
    exact ih h.2 (cancelFactor x y _ h.1 (by grind))

private theorem kills (j : Nat) (ys xs : List K) (h : ∀ x ∈ xs, x ∈ ys) :
    test j ys xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [test, vanishes x ys (h x (by simp)), Semiring.mul_zero,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), Semiring.add_zero]

private theorem headOccurs (x : K) (xs zs : List K) (fresh : x ∉ xs) (nz : x ≠ 0)
    (h : ∀ j, 1 ≤ j → j ≤ (x :: xs).length + zs.length →
      moment (x :: xs) j = moment zs j) : x ∈ zs := by
  apply Classical.byContradiction
  intro absent
  have e := interpolate (x :: xs) zs (xs ++ zs) 1 (by
    intro i hi hu
    apply h i hi
    simp only [List.length_append, List.length_cons] at *
    omega)
  rw [test, Semiring.pow_one,
    kills 1 _ xs (fun u hu => List.mem_append.mpr (Or.inl hu)),
    kills 1 _ zs (fun u hu => List.mem_append.mpr (Or.inr hu)), Semiring.add_zero] at e
  exact isolated x _ (by simp [fresh, absent]) nz e

private theorem appendMoment (xs ys : List K) (j : Nat) :
    moment (xs ++ ys) j = moment xs j + moment ys j := by
  induction xs with
  | nil =>
    simp only [List.nil_append, moment, List.map_nil, List.sum_nil]
    grind
  | cons x xs ih =>
    change x ^ j + moment (xs ++ ys) j = (x ^ j + moment xs j) + moment ys j
    rw [ih, Semiring.add_assoc]

/-- At most n competitors, with multiplicities allowed, against n distinct units. -/
theorem recover (xs zs : List K) (distinct : xs.Nodup) (nz : ∀ x ∈ xs, x ≠ 0)
    (size : zs.length ≤ xs.length)
    (h : ∀ j, 1 ≤ j → j ≤ xs.length + zs.length → moment xs j = moment zs j) :
    xs.Perm zs := by
  induction xs generalizing zs with
  | nil =>
    have e : zs = [] := by simpa using size
    rw [e]
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp distinct
    have occ := headOccurs x xs zs fresh (nz x (by simp)) h
    obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp occ
    refine List.Perm.trans (.cons x (ih (left ++ right) nd
      (fun u hu => nz u (List.mem_cons_of_mem _ hu)) ?_ ?_)) List.perm_middle.symm
    · simp only [List.length_append, List.length_cons] at size ⊢
      omega
    · intro j hj hj'
      have e := h j hj (by
        simp only [List.length_append, List.length_cons] at hj' ⊢
        omega)
      rw [appendMoment] at e
      change x ^ j + moment xs j = moment left j + (x ^ j + moment right j) at e
      rw [appendMoment]
      grind

theorem recoverSix (xs zs : List K) (six : xs.length = 6) (distinct : xs.Nodup)
    (nz : ∀ x ∈ xs, x ≠ 0) (size : zs.length ≤ 6)
    (h : ∀ j, 1 ≤ j → j ≤ 12 → moment xs j = moment zs j) : xs.Perm zs := by
  apply recover xs zs distinct nz (by omega)
  intro j hj hu
  exact h j hj (by omega)

variable [IsCharP K 2]

theorem pairPowers (a b : K) (h : a*b = 1) :
    a^3+b^3 = (a+b)^3+(a+b) ∧ a^5+b^5 = (a+b)^5+(a+b)^3+(a+b) := by
  constructor <;> grind

theorem samePair (a b c d : K) (h : a*b=1) (g : c*d=1) (s : a+b=c+d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have f : (a-c)*(a-d)=0 := by grind
  by_cases z : a-c=0
  · grind
  have u := Field.mul_inv_cancel (a:=a-c) z
  have v : a-d=0 := by grind
  grind

theorem squareMoment (xs : List K) (j : Nat) :
    moment xs (j+j) = (moment xs j)^2 := by
  induction xs with
  | nil => change (0:K) = 0^2; grind
  | cons a xs ih =>
    change a^(j+j) + moment xs (j+j) = (a^j + moment xs j)^2
    rw [Semiring.pow_add, ih]
    grind

theorem recoverPairs (xs zs : List K) (three : xs.length = 3)
    (nd : xs.Nodup) (nz : ∀ x ∈ xs, x ≠ 0) (size : zs.length ≤ 3)
    (one : moment xs 1 = moment zs 1)
    (cube : moment xs 3 + moment xs 1 = moment zs 3 + moment zs 1)
    (fifth : moment xs 5 + moment xs 3 + moment xs 1 =
      moment zs 5 + moment zs 3 + moment zs 1) : xs.Perm zs := by
  have t : moment xs 3 = moment zs 3 := by grind
  have u : moment xs 5 = moment zs 5 := by grind
  have sq (j : Nat) (e : moment xs j = moment zs j) :
      moment xs (j+j) = moment zs (j+j) := by rw [squareMoment, squareMoment, e]
  apply recover xs zs nd nz (by omega)
  intro j hj hj'
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact one
  · exact sq 1 one
  · exact t
  · exact sq 2 (sq 1 one)
  · exact u
  · exact sq 3 t

#print axioms pairPowers
#print axioms samePair
#print axioms squareMoment
#print axioms recoverPairs
#print axioms recover
#print axioms recoverSix
end TraceMoments
