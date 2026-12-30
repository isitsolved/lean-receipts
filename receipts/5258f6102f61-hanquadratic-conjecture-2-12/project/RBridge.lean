import RBridgeLaws
import RBridgeLocal

/-! Passage from the enclosing regions to the scalar identities at c = 2. -/
namespace BinaryHan.Two

namespace Table
variable (T : Table)

theorem odd_laws (cert : Certified) (n : ℕ) (hn : 1 ≤ n) :
    T.weight (2*n+1)*(1-T.beta (2*n+1)) =
      2 + (1+T.beta n-T.weight (n+1)) - (2-T.weight (2*n+1))*(1+T.beta (2*n)) ∧
    (2-T.weight (2*n+1))*T.weight (2*n)*((T.beta (2*n))^2+(2-1)) =
      (T.beta n)^2+(2-1) := by
  by_cases hc : n=1
  · subst n
    norm_num [weight, beta, T.ds2, T.ds3, W, B]
  have h : 2 ≤ n := by omega
  have hr := T.regular cert n h
  rw [T.weight_odd n h, T.weight_even n h, T.beta_even cert n h, T.beta_odd cert n h,
    T.beta_eq n h, show T.weight (n+1) = W (T.s n).t from congrArg W (T.aligned cert n h).1.symm]
  exact jac_odd _ _ _ hr.hz hr.ht hr.hyz

theorem even_laws (cert : Certified) (n : ℕ) (hn : 2 ≤ n) :
    T.weight (2*n)*(1-T.beta (2*n)) =
      2 + (T.weight n-1-T.beta n) - (2-T.weight (2*n))*(1+T.beta (2*n-1)) ∧
    (2-T.weight (2*n))*T.weight (2*n-1)*((T.beta (2*n-1))^2+(2-1)) =
      -(T.weight n*(2-T.weight n)) := by
  by_cases hc : n=2
  · subst n
    norm_num [weight, beta, T.ds2, T.ds3, T.ds4, W, B]
  let m := n-1
  have h : 2 ≤ m := by unfold m; omega
  have hr := T.regular cert m h
  have ha : Aligned (T.s m) (T.s n) := by
    convert T.aligned cert m h using 1
    unfold m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [T.weight_even n hn, T.beta_even cert n hn, T.beta_eq n hn, show 2*n-1=2*m+1 by omega,
      T.weight_odd m h, T.beta_odd cert m h, show T.weight n = W (T.s m).t from congrArg W ha.1.symm]
  exact jac_even _ _ _ _ hr.hz hr.ht (T.regular cert n hn).hyz ha.2

theorem laws (cert : Certified) : Laws 2 T.weight T.beta where
  b1 := by norm_num [beta]
  pos := T.weight_pos cert
  firstV := by norm_num [weight, beta, T.ds2, W]
  firstU := by norm_num [weight, beta, T.ds2, W, B]
  evenU n h := (T.even_laws cert n h).1
  evenV n h := (T.even_laws cert n h).2
  oddU n h := (T.odd_laws cert n h).1
  oddV n h := (T.odd_laws cert n h).2

end Table

theorem supply (cert : Certified) : ∃ w b, Laws 2 w b :=
  ⟨table.weight, table.beta, table.laws cert⟩

end BinaryHan.Two
