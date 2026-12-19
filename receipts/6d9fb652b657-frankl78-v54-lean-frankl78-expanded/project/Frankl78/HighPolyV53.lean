import Frankl78.HighScalarV53
namespace Frankl78
set_option maxHeartbeats 5000000

/-- A lower bound for a quadratic beyond a specified integer. -/
theorem quad_positive_v53 (a b p q r s c l : ℕ) (hl : l≤c) (ha : b≤a)
    (hm : 2*b*l+q ≤ 2*a*l+p)
    (hp : b*l*l+q*l+s < a*l*l+p*l+r) :
    b*c*c+q*c+s < a*c*c+p*c+r := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
  have h1 := Nat.mul_le_mul_right u hm
  have h2 := Nat.mul_le_mul_right (u*u) ha
  nlinarith only [hp,h1,h2]

def poly_cert_v53 (n a b L l r s : ℕ) : Prop :=
  let x := (n-11)*50
  let y := n*r
  let p := (n-11)*16*n*n+n*r*L
  let q := (n-11)*(269+4*(a+b))*n+n*s+n*r*(3*a+2*b)
  y≤x ∧ 2*y*l+q≤2*x*l+p ∧
    y*l*l+q*l+n*s*(3*a+2*b)<x*l*l+p*l+n*s*L

instance (n a b L l r s : ℕ) : Decidable (poly_cert_v53 n a b L l r s) := by
  unfold poly_cert_v53; infer_instance

theorem poly_false_v53 (n a b c E L l r s : ℕ) (hl : l≤c) (he : E+L≤c+3*a+2*b)
    (hpc : poly_cert_v53 n a b L l r s)
    (hp : (n-11)*(16*n*n*c+50*c*c) ≤ (n-11)*((269+4*(a+b))*n*c)+n*(r*c+s)*E) : False := by
  obtain ⟨ha,hm,ht⟩ := hpc
  have hw := quad_positive_v53 ((n-11)*50) (n*r) ((n-11)*16*n*n+n*r*L)
    ((n-11)*(269+4*(a+b))*n+n*s+n*r*(3*a+2*b)) (n*s*L) (n*s*(3*a+2*b)) c l hl ha hm ht
  have hu := Nat.mul_le_mul_left (n*(r*c+s)) he
  nlinarith only [hw,hp,hu]

theorem poly_both_v53 (n a b c E L l : ℕ) (hl : l≤c) (he : E+L≤c+3*a+2*b)
    (hpc : poly_cert_v53 n a b L l 0 81 ∧ poly_cert_v53 n a b L l 4 5)
    (hp : (n-11)*(16*n*n*c+50*c*c) ≤ (n-11)*((269+4*(a+b))*n*c)+n*max 81 (4*c+5)*E) : False := by
  rcases le_total 81 (4*c+5) with h|h
  · rw [max_eq_right h] at hp
    exact poly_false_v53 n a b c E L l 4 5 hl he hpc.2 hp
  rw [max_eq_left h] at hp
  exact poly_false_v53 n a b c E L l 0 81 hl he hpc.1 (by simpa using hp)

theorem quadratic_pent_v53 (n a b c E : ℕ) (hn : 14≤n)
    (hp : ∀ i : ℕ, (n-11)*((16*n+10*(2*i+1))*c) ≤
        (n-11)*((269+4*(a+b))*c+2*n*(i*(i+1))) + max 81 (4*c+5)*E) :
    (n-11)*(16*n*n*c+50*c*c) ≤ (n-11)*((269+4*(a+b))*n*c)+n*max 81 (4*c+5)*E := by
  let i := (5*c)/n
  have hi : n*i≤5*c := Nat.mul_div_le _ _
  have hh : 5*c≤n*(i+1) := by
    have h : 5*c/n < i+1 := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<n)).mp h
    rw [Nat.mul_comm n]; exact this.le
  have ht : 50*c*c+2*n*n*(i*(i+1))≤10*n*(2*i+1)*c := by
    have h3 : (0:ℤ)≤5*(c:ℤ)-n*i := by zify at hi; omega
    have h4 : (0:ℤ)≤n*((i:ℤ)+1)-5*c := by zify at hh; omega
    have := mul_nonneg h3 h4
    zify
    nlinarith only [this]
  nlinarith only [Nat.mul_le_mul_left (n-11) ht,Nat.mul_le_mul_left n (hp i)]

#print axioms quadratic_pent_v53
#print axioms poly_both_v53
end Frankl78
