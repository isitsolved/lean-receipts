import HMatrixBorder
import HMatrixTail

/-!
The integer border reduction applied to a principal section and the next
one, two, three or four indices of an anti-triangular block.
-/
namespace Han.Step
open Matrix

variable (S : ℕ → ℕ → ℤ)

def head (s : ℕ) := Matrix.of (fun i j : Fin s => S i.val j.val)

private def cross (s r : ℕ) :=
  Matrix.of (fun (i : Fin s) (j : Fin r) => S i.val (s + j.val))

private def tail (s r : ℕ) :=
  Matrix.of (fun i j : Fin r => S (s+i.val) (s+j.val))

private theorem split (hs : ∀ i j, S i j = S j i) (s r : ℕ) :
    (head S (s+r)).det =
    (fromBlocks (head S s) (cross S s r) (cross S s r)ᵀ (tail S s r)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext i j
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inl j => exact hs (s+i.val) j.val
    | inr j => rfl

variable (hs : ∀ i j, S i j = S j i) (hd : ∀ i, 2 ∣ S i i)
variable {s d r : ℕ}

private theorem lo (h : Block S s d) (i j : Fin r)
    (hij : i.val + j.val + 1 < d) : 2 ∣ tail S s r i j := by
  apply (h i.val (by omega)).1 (s+j.val)
  omega

private theorem edge (h : Block S s d) (i j : Fin r)
    (hij : i.val + j.val + 1 = d) : Exact 0 (tail S s r i j) := by
  rw [Exact.zero_iff]
  change ¬ 2 ∣ S (s+i.val) (s+j.val)
  rw [show s+j.val = s+d-1-i.val by omega]
  exact (h i.val (by omega)).2

include hs hd

private theorem shift (h : Block S s d) (ho : Exact 0 (head S s).det) (hr : r ≤ d) :
    ∃ K, Border.Preserves (tail S s r) K ∧
      ∀ e, Exact e K.det → Exact e (head S (s+r)).det := by
  rw [split S hs s r]
  refine Border.reduce _ _ _ (fun i j => hs _ _) (fun i => hd _)
    (fun i j => hs _ _) ho ?_
  intro i j
  change 2 ∣ S i.val (s+j.val)
  rw [hs]
  exact (h j.val (by omega)).1 i.val (by omega)

theorem full (h : Block S s d) (ho : Exact 0 (head S s).det) :
    Exact 0 (head S (s+d)).det := by
  obtain ⟨K,p,hk⟩ := shift S hs hd h ho (le_refl d)
  apply hk 0
  apply Tail.anti
  · intro i j h'
    exact p.even _ _ (lo S h i j h')
  · intro i j h'
    exact p.low 0 (by decide) _ _ (edge S h i j h')

theorem one (h : Block S s d) (ho : Exact 0 (head S s).det)
    (hd' : 1 ≤ d) (e : ℕ) (he : e ≤ 2) (ha : Exact e (S s s)) :
    Exact e (head S (s+1)).det := by
  obtain ⟨K,p,hk⟩ := shift S hs hd h ho hd'
  apply hk e
  rw [det_fin_one]
  by_cases h' : e ≤ 1
  · exact p.low _ h' _ _ ha
  · obtain rfl : e = 2 := by omega
    exact p.two _ ha

theorem two (h : Block S s 4) (ho : Exact 0 (head S s).det)
    (ha : Exact 2 (S s s)) (hb : Exact 1 (S s (s+1))) :
    Exact 2 (head S (s+2)).det := by
  obtain ⟨K,p,hk⟩ := shift S hs hd h ho (show 2 ≤ 4 by decide)
  apply hk 2
  exact Tail.two K p.symm (p.two _ ha) (p.low _ (by decide) _ _ hb)
    (p.even _ _ (hd _))

theorem three (h : Block S s 4) (ho : Exact 0 (head S s).det)
    (ha : Exact 2 (S s s)) : Exact 2 (head S (s+3)).det := by
  obtain ⟨K,p,hk⟩ := shift S hs hd h ho (show 3 ≤ 4 by decide)
  apply hk 2
  refine Tail.three K p.symm (p.two _ ha) (p.even _ _ ?_) (p.even _ _ ?_)
    (p.even _ _ (hd _)) (p.low 0 (by decide) _ _ ?_) (p.even _ _ (hd _))
  · exact lo S h _ _ (by decide)
  · exact lo S h _ _ (by decide)
  · exact edge S h _ _ (by decide)

end Han.Step
