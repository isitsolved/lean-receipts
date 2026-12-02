import Mathlib.Tactic

namespace CubeCells

private theorem nat_stabilizes (d : ℕ → ℕ) (hm : ∀ k, d (k+1) ≤ d k) :
    ∃ K, ∀ k ≥ K, d (k+1) = d k := by
  classical
  have ha := antitone_nat_of_succ_le hm
  have exists_minimum_candidate : ∃ m, ∃ i, d i=m := ⟨d 0,0,rfl⟩
  let M := Nat.find exists_minimum_candidate
  have ex : ∃ i, d i=M := Nat.find_spec exists_minimum_candidate
  obtain ⟨i,hi⟩ := ex
  have least (j : ℕ) : M ≤ d j := Nat.find_min' exists_minimum_candidate ⟨j,rfl⟩
  refine ⟨i,fun j hj => ?_⟩
  exact le_antisymm (hm j) ((ha hj).trans (hi ▸ least (j+1)))

theorem period_arith (a : ℕ → ℕ) (G : ℕ → ℕ → Prop)
    (hsize : ∀ n, n ≤ 48*a n)
    (hmin : ∀ n m, G n m → a n ≤ m)
    (hfree : ∀ n, 47*a n<n → G n (a n))
    (hnext : ∀ n m, G n m → G (n+48) (m+1))
    (hseed : ∀ r : Fin 48, ∃ n m, n%48=r.val ∧ G n m) :
    ∃ N, ∀ n ≥ N, a (n+48) = a n+1 := by
  classical
  have byclass (r : Fin 48) : ∃ N, ∀ n ≥ N, n%48=r.val → a (n+48) = a n+1 := by
    obtain ⟨s,t,hr,hs⟩ := hseed r
    have iter (k : ℕ) : G (s+48*k) (t+k) := by
      induction k with
      | zero => simpa using hs
      | succ k ih => simpa [Nat.mul_succ,Nat.add_assoc] using hnext _ _ ih
    let B := 47*t+1
    let x (k : ℕ) := s+48*(B+k)
    have xstep (k : ℕ) : x (k+1)=x k+48 := by dsimp [x]; omega
    have bounded (k : ℕ) : a (x (k+1)) ≤ a (x k)+1 := by
      have h := hmin _ _ (iter (B+k))
      have h₁ : 47*a (x k)<x k := by dsimp [x,B] at *;omega
      rw [xstep]
      exact hmin _ _ (hnext _ _ (hfree _ h₁))
    let d (k : ℕ) := 48*a (x k) - x k
    have mono (k : ℕ) : d (k+1) ≤ d k := by
      dsimp [d]
      have := bounded k
      have := xstep k
      omega
    obtain ⟨K,hK⟩ := nat_stabilizes d mono
    refine ⟨x K,fun n hn hr' => ?_⟩
    let k := (n-s)/48-B
    have rep : n=x k := by dsimp [x,k,B] at *; omega
    have hk : K≤k := by dsimp [x,k,B] at *;omega
    have eqn := hK k hk
    have h0 := hsize (x k)
    have h1 := hsize (x (k+1))
    dsimp [d] at eqn
    rw [xstep] at h1 eqn
    rw [rep]
    omega
  choose b hb using byclass
  refine ⟨Finset.univ.sup b,fun n hn => ?_⟩
  let r : Fin 48 := ⟨n%48,Nat.mod_lt _ (by decide)⟩
  exact hb r n ((Finset.le_sup (Finset.mem_univ r)).trans hn) rfl

#print axioms period_arith
end CubeCells
