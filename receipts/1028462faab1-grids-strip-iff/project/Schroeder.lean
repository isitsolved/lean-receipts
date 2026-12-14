import Std
set_option autoImplicit false
namespace Grid

/-- Sums over splits i + j = n, with the left index increasing. -/
def cuts (a b : Nat → Nat) (n : Nat) :=
  ((List.range (n+1)).map fun i => a i * b (n-i)).sum

def Large (s : Nat → Nat) :=
  s 0 = 1 ∧ ∀ n, s (n+1) = s n + cuts s s n

/-- a(n) counts size n+1. d(n) counts those with a direct cut.
    The input equations use the FIRST direct cut. -/
def Canonical (a d : Nat → Nat) :=
  a 0 = 1 ∧ d 0 = 0 ∧
  (∀ n, a (n+1) = 2*d (n+1)) ∧
  (∀ n, d (n+1) = cuts (fun i => a i - d i) a n)

theorem doubled_tail {a d : Nat → Nat} (h : Canonical a d) (n : Nat)
    (L : List Nat) (nz : ∀ i ∈ L, 0<i) :
    2 * (L.map (fun i => (a i - d i) * a (n-i))).sum =
      (L.map (fun i => a i * a (n-i))).sum := by
  induction L with
  | nil => simp
  | cons i l ih =>
    have u := nz i List.mem_cons_self
    have e : 2*(a i - d i) = a i := by
      cases i with
      | zero => omega
      | succ j => have := h.2.2.1 j; omega
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,
      ih (fun j m => nz j (List.mem_cons_of_mem _ m)),← Nat.mul_assoc,e]

theorem schroeder {a d : Nat → Nat} (h : Canonical a d) : Large a := by
  refine ⟨h.1,fun n => ?_⟩
  have t := doubled_tail h n ((List.range n).map Nat.succ)
    (by intro i e; obtain ⟨j,_,rfl⟩ := List.mem_map.mp e; omega)
  rw [h.2.2.1,h.2.2.2]
  unfold cuts
  rw [List.range_succ_eq_map,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
    Nat.mul_add,t]
  simp only [h.1,h.2.1,Nat.sub_zero,Nat.one_mul]
  omega

theorem large_unique {a b : Nat → Nat} (h : Large a) (g : Large b) : a=b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h.1.trans g.1.symm
    | succ k =>
      rw [h.2,g.2,ih k (by omega)]
      unfold cuts
      congr 2
      apply List.map_inj_left.mpr
      intro i v
      have := List.mem_range.mp v
      rw [ih i (by omega),ih (k-i) (by omega)]

#print axioms schroeder
#print axioms large_unique
end Grid

