import Geometry
import Mathlib.Data.Finset.Prod

namespace IIS

private theorem locations {x H n p : ℕ} (xp : 0 < x) (p1 : x < p) (p2 : p ≤ x+H) :
    n/(x+H) ≤ n/p ∧ n/p < n/(x+H) + (n*H/x^2 + 2) := by
  constructor
  · exact Nat.div_le_div_left p2 (by omega)
  let b := n/(x+H)
  have hi : n < (b+1)*(x+H) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (by dsimp [b]; omega)
  have e1 : n/p*x ≤ n := (Nat.mul_le_mul_left _ p1.le).trans (Nat.div_mul_le_self _ _)
  have e2 : n*x ≤ (b+1)*x^2+n*H := by
    by_cases h : n ≤ (b+1)*x
    · nlinarith only [Nat.mul_le_mul_right x h, Nat.zero_le (n*H)]
    · nlinarith only [Nat.mul_le_mul_right x hi.le, Nat.mul_le_mul_right H (le_of_not_ge h)]
  have e3 : n*H < (n*H/x^2+1)*x^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  change n/p < b+(n*H/x^2+2)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (x^2))
  nlinarith only [Nat.mul_le_mul_right x e1,e2,e3]

private theorem near {k n x H p q : ℕ} (bad : ¬ Hit k n) (half : x = k/2)
    (sm : 100*H ≤ x) (hn : 0 < n) (gp : Good k p) (gq : Good k q)
    (p2 : p ≤ x+H) (q2 : q ≤ x+H) (eq : n/p = n/q) :
    (q:ℤ)-p < (↑(3*x*H/n+1 : ℕ) : ℤ) := by
  let w := 3*x*H/n+1
  let Q := n/p+1
  have pos := gp.1.pos
  have nt : n < Q*p := (Nat.div_lt_iff_lt_mul pos).mp (by dsimp [Q]; omega)
  have wt : 3*x*H < w*n := (Nat.div_lt_iff_lt_mul hn).mp (by dsimp [w]; omega)
  have hw : 2*H < w*Q := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
    have h1 := Nat.mul_le_mul_right H (show 2*p ≤ 3*x by omega)
    nlinarith only [h1,wt,Nat.mul_le_mul_left w nt.le]
  have tp := strip bad gp.1 gp.2.2.1 gp.2.2.2
  have tq := strip bad gq.1 gq.2.2.1 gq.2.2.2
  rw [← eq] at tq
  have hq : (q:ℤ)*Q - (p:ℤ)*Q ≤ 2*H := by simp only [Q,Nat.cast_add,Nat.cast_one]; omega
  have hw' : 2*(H:ℤ) < (w:ℤ)*Q := by exact_mod_cast hw
  change (q:ℤ)-p < (w:ℤ)
  apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg Q)
  linarith only [hw',hq]

theorem count_bound {k n x H : ℕ} (bad : ¬ Hit k n) (half : x = k/2)
    (sm : 100*H ≤ x) (xp : 0 < x) (hn : 0 < n)
    (S : Finset ℕ) (rangeS : ∀ p ∈ S, Good k p ∧ x < p ∧ p ≤ x+H) :
    S.card ≤ (n*H/x^2 + 2)*(3*x*H/n + 1) := by
  let w := 3*x*H/n+1
  let m := n*H/x^2 + 2
  let b := n/(x+H)
  let F := fun p => (n/p-b, p%w)
  have h : S.card ≤ ((Finset.range m) ×ˢ (Finset.range w)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      obtain ⟨_,lo,hi⟩ := rangeS p hp
      have h := locations (n := n) xp lo hi
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [F,m,b]; omega),
        Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
    · intro p hp q hq he
      obtain ⟨gp,lp,up⟩ := rangeS p hp
      obtain ⟨gq,lq,uq⟩ := rangeS q hq
      have hp' := locations (n := n) xp lp up
      have hq' := locations (n := n) xp lq uq
      have e : n/p-b = n/q-b := congrArg Prod.fst he
      have eq : n/p=n/q := by dsimp [b] at e; omega
      have em : p ≡ q [MOD w] := congrArg Prod.snd he
      apply em.eq_of_abs_lt
      have u := near bad half sm hn gp gq up uq eq
      have v := near bad half sm hn gq gp uq up eq.symm
      exact abs_lt.mpr ⟨by have z := neg_lt_neg v; rw [neg_sub] at z; exact z,u⟩
  simpa only [Finset.card_product,Finset.card_range] using h

/-- In the intermediate range a single explicit prime-count bound suffices. -/
theorem medium_hit {k n x H : ℕ} (half : x = k/2)
    (sm : 100*H ≤ x) (xp : 0 < x) (hn : 0 < n)
    (lo : x^2 ≤ 7*n*H + 3*x*H) (hi : n ≤ 15*x*H)
    (S : Finset ℕ) (rangeS : ∀ p ∈ S, Good k p ∧ x < p ∧ p ≤ x+H)
    (many : 66*H^2 + 2*x < S.card*x) : Hit k n := by
  by_contra bad
  have h := count_bound bad half sm xp hn S rangeS
  have t1 : (n*H/x^2+2)*x^2 ≤ n*H+2*x^2 := by
    linarith only [Nat.div_mul_le_self (n*H) (x^2)]
  have t2 : (3*x*H/n+1)*n ≤ 3*x*H+n := by
    linarith only [Nat.div_mul_le_self (3*x*H) n]
  have t3 := Nat.mul_le_mul t1 t2
  have t4 := Nat.mul_le_mul_right (x^2*n) h
  have lo' : x^2 ≤ 8*n*H := by
    linarith only [lo,Nat.mul_le_mul_left x sm,Nat.zero_le (x*H)]
  have t5 := Nat.mul_le_mul_right (n*H) hi
  have t6 := Nat.mul_le_mul_right (6*x*H) lo'
  have t7 := mul_lt_mul_of_pos_right many (show 0 < x*n by positivity)
  linarith only [t3,t4,t5,t6,t7]

#print axioms medium_hit
end IIS
