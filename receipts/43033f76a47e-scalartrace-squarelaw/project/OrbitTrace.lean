import Fourier
set_option autoImplicit false
namespace OrbitTrace
open Lean.Grind Trace47
set_option maxHeartbeats 5000000
variable {K : Type} [Field K] [IsCharP K 2]
theorem seventh (a b : K) :
    a^7+21*a^5*b+105*a^3*b^2+105*a*b^3=a*(a^2+b)^3 := by grind

theorem nonzeroSquare (a b : K) (hn : a ≠ 0)
    (h : a^7+21*a^5*b+105*a^3*b^2+105*a*b^3=0) :
    b=a^2 := by
  rw [seventh] at h
  have inv := Field.mul_inv_cancel (a:=a) hn
  by_cases q : a^2+b=0
  · grind
  have iv := Field.mul_inv_cancel (a:=a^2+b) q
  have p : (a^2+b)^3=0 := by grind
  have r : (a^2+b)^2=0 := by grind
  grind

theorem squareLaw {R : Type} [Add R] [Mul R] (T : R → K)
    (linear : ∀ a b, T (a+b)=T a+T b)
    (diag : ∀ a b, T ((a+b)*(a+b))=T (a*a)+T (b*b))
    (identity : ∀ x, (T x)^7+21*(T x)^5*T (x*x)+105*(T x)^3*T (x*x)^2+
      105*T x*T (x*x)^3=0) (x : R) : T (x*x)=T x^2 := by
  by_cases z : T x = 0
  · by_cases all : ∀ y, T y = 0
    · rw [all,all]; grind
    have e : ∃ y, T y ≠ 0 := by
      apply Classical.byContradiction
      intro h
      exact all fun y => Classical.byContradiction fun ny => h ⟨y,ny⟩
    obtain ⟨y,hy⟩ := e
    have r := nonzeroSquare _ _ hy (identity y)
    have h : T (x+y) ≠ 0 := by rw [linear,z]; grind
    have q := nonzeroSquare _ _ h (identity (x+y))
    rw [diag,linear,z,r] at q
    grind
  exact nonzeroSquare _ _ z (identity x)

theorem centralPair {V H : Type}
    (z : K) (d : Nat) (hd : Allowed d) (prim : Primitive47 z)
    (conj : Nat → V → V) (id0 : ∀ x, conj 0 x = x)
    (pair : V → H → Nat → K)
    (sep : ∀ x y, (∀ h j, pair x h j = pair y h j) → x = y)
    (small : ∀ x h, (pair x h 0)^(2^(6*d)) = pair x h 0)
    (shape : ∀ x h, ∃ (a : Nat → K) (b c : K), ∀ i j : Nat,
      pair (conj i x) h j =
        a j + (b*z^j)*(z^2)^i + (c*(z^46)^j)*(z^45)^i)
    (x : V) (i : Nat) : conj i x = x := by
  apply sep
  intro h j
  obtain ⟨a,b,c,t⟩ := shape x h
  have f : ∀ n : Nat, n < 5 → a 0+b*(z^2)^n+c*(z^45)^n =
      (a 0+b*(z^2)^n+c*(z^45)^n)^(2^(6*d)) := by
    intro n _
    have y := t n 0
    simp only [Semiring.pow_zero,Semiring.mul_one] at y
    rw [← y]
    exact (small _ _).symm
  obtain ⟨hb,hc⟩ := central z _ _ _ d hd prim f
  have p := t 0 j
  rw [id0] at p
  rw [t i j,p,hb,hc]
  grind

omit [IsCharP K 2] in
theorem twelve (a b : Nat → K)
    (sa : ∀ i, a (2*i) = (a i)^2) (sb : ∀ i, b (2*i) = (b i)^2)
    (odd : ∀ j ∈ ([1,3,5,7,9,11] : List Nat), a j=b j)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 12) : a i=b i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i % 2 = 0
    · have e := ih (i/2) (by omega) (by omega) (by omega)
      exact (show 2*(i/2)=i by omega) ▸
        (show a (2*(i/2))=b (2*(i/2)) by rw [sa,sb,e])
    · apply odd
      simp only [List.mem_cons, List.not_mem_nil]
      omega

#print axioms seventh
#print axioms nonzeroSquare
#print axioms squareLaw
#print axioms centralPair
#print axioms twelve
end OrbitTrace
