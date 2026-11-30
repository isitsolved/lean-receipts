import DecayCompletion
import Mathlib.Combinatorics.Pigeonhole

namespace DecayClassification

def replica {n g : ℕ} (x : Fin n) (i : Fin g) : Fin (n*g) := finProdFinEquiv (x,i)
def origin {n g : ℕ} (w : Fin (n*g)) : Fin n := (finProdFinEquiv.symm w).1
def part {n g : ℕ} (w : Fin (n*g)) : Fin g := (finProdFinEquiv.symm w).2

@[simp] theorem origin_replica {n g} (x : Fin n) (i : Fin g) : origin (replica x i) = x := by
  simp [origin,replica]
@[simp] theorem part_replica {n g} (x : Fin n) (i : Fin g) : part (replica x i) = i := by
  simp [part,replica]
@[simp] theorem replica_origin_part {n g} (w : Fin (n*g)) : replica (origin w) (part w) = w := by
  exact finProdFinEquiv.apply_symm_apply w

theorem replica_lt {n g} {x y : Fin n} (i j : Fin g) (h : x < y) :
    replica x i < replica y j := by
  change i.val + g*x.val < j.val + g*y.val
  have xy : x.val+1 ≤ y.val := h
  have := Nat.mul_le_mul_left g xy
  rw [Nat.mul_succ] at this
  omega

/-- Each old edge supports g² distinct edges of the enlarged graph, including
all pairs of possibly different parts. -/
theorem copy_capacity (n g : ℕ) : (edges n).card * (g*g) ≤ (edges (n*g)).card := by
  classical
  let S := (edges n) ×ˢ (Finset.univ : Finset (Fin g × Fin g))
  let f (z : (Fin n × Fin n) × (Fin g × Fin g)) := (replica z.1.1 z.2.1,replica z.1.2 z.2.2)
  have le : S.card ≤ (edges (n*g)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have ho := (Finset.mem_product.mp hz).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,replica_lt _ _ (Finset.mem_filter.mp ho).2⟩
    · intro x _ y _ eq
      have inv := congrArg (fun p : Fin (n*g) × Fin (n*g) =>
        ((origin p.1,origin p.2),(part p.1,part p.2))) eq
      simpa [f] using inv
  simpa [S] using le

def internal (n g : ℕ) : Finset (Fin (n*g) × Fin (n*g)) :=
  (edges (n*g)).filter fun e => part e.1 = part e.2

def originalColor {n g : ℕ} (c : Fin n × Fin n → ℕ) (e : Fin (n*g) × Fin (n*g)) : ℕ :=
  c (origin e.1,origin e.2)

theorem internal_count {n : ℕ} (g : ℕ) (c : Fin n × Fin n → ℕ) (i : ℕ) :
    ((internal n g).filter (fun e => originalColor c e = i)).card ≤
      ((edges n).filter (fun e => c e = i)).card * g := by
  classical
  let T := ((edges n).filter (fun e => c e = i)) ×ˢ (Finset.univ : Finset (Fin g))
  have le : ((internal n g).filter (fun e => originalColor c e = i)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun e => ((origin e.1, origin e.2), part e.1))
    · intro e he
      obtain ⟨hin,hcol⟩ := Finset.mem_filter.mp he
      obtain ⟨he,eqp⟩ := Finset.mem_filter.mp hin
      have lt := (Finset.mem_filter.mp he).2
      have order : origin e.1 < origin e.2 := by
        by_contra! rev
        rcases rev.eq_or_lt with eq | gt
        · have same : e.1 = e.2 := by
            calc
              e.1 = replica (origin e.1) (part e.1) := (replica_origin_part _).symm
              _ = e.2 := by rw [← eq,eqp,replica_origin_part]
          exact lt.ne same
        · have h' := replica_lt (part e.2) (part e.1) gt
          simp only [replica_origin_part] at h'
          exact (not_lt_of_ge h'.le) lt
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,order⟩,hcol⟩,Finset.mem_univ _⟩
    · intro e he z hz eq
      have ep := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have zp := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      have inv := congrArg (fun v : (Fin n × Fin n) × Fin g =>
        (replica v.1.1 v.2, replica v.1.2 v.2)) eq
      have e2 : replica (origin e.2) (part e.1) = e.2 := by rw [ep,replica_origin_part]
      have z2 : replica (origin z.2) (part z.1) = z.2 := by rw [zp,replica_origin_part]
      simpa only [e2,z2,replica_origin_part] using inv
  simpa [T] using le

end DecayClassification
