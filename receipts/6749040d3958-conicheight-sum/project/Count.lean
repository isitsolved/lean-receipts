import Std

namespace GonCount
set_option autoImplicit false

def deficit (e : Nat) : Nat :=
  18 - (Nat.gcd e 2 + Nat.gcd e 7 + Nat.gcd e 9)

theorem localBound (e : Nat) (he : 0 < e) : 16 ≤ deficit e + e := by
  by_cases h : e < 16
  · have chk : ∀ i : Fin 16, 0 < i.val → 16 ≤ deficit i.val + i.val := by decide +kernel
    exact chk ⟨e,h⟩ he
  omega

theorem sumBound (L : List Nat) (pos : ∀ e ∈ L, 0 < e) :
    16 * L.length ≤ (L.map deficit).sum + L.sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have h := localBound e (pos e (by simp))
    have s := ih (fun a ha => pos a (by simp [ha]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem genera (n d r R g18 g54 : Nat) (deg : d=360*n^2+48)
    (rh : d+12 ≤ 6*r) (sm : 16*r ≤ R+d)
    (abs : 2*g18+34=R) (inn : 2*g54+106=3*R) :
    300*n^2+39 ≤ g18 ∧ 900*n^2+115 ≤ g54 := by omega

theorem listGenera (n g18 g54 : Nat) (L : List Nat) (pos : ∀ e ∈ L, 0 < e)
    (deg : L.sum=360*n^2+48) (rh : L.sum+12 ≤ 6*L.length)
    (abs : 2*g18+34=(L.map deficit).sum)
    (inn : 2*g54+106=3*(L.map deficit).sum) :
    300*n^2+39 ≤ g18 ∧ 900*n^2+115 ≤ g54 :=
  genera n _ _ _ g18 g54 deg rh (sumBound L pos) abs inn

theorem thresholds (n g18 g54 : Nat) (hn : 2 ≤ n)
    (h : 300*n^2+39 ≤ g18 ∧ 900*n^2+115 ≤ g54) :
    17^2 < g18 ∧ 53^2 < g54 := by
  have sq : 4 ≤ n^2 := by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.mul_le_mul hn hn
  omega

theorem firstCase (g18 g54 : Nat) (a : 2*g18+34=1616) (b : 2*g54+106=3*1616) :
    g18=791 ∧ g54=2371 ∧ 17^2 < g18 ∧ 53*44 < g54 := by omega

-- Two known poles of order five for odd n can be placed first.
theorem twoFives (n g18 g54 : Nat) (L : List Nat) (pos : ∀ e ∈ L, 0 < e)
    (deg : (5::5::L).sum=360*n^2+48)
    (rh : (5::5::L).sum+12 ≤ 6*(5::5::L).length)
    (abs : 2*g18+34=((5::5::L).map deficit).sum)
    (inn : 2*g54+106=3*((5::5::L).map deficit).sum) :
    300*n^2+43 ≤ g18 ∧ 900*n^2+127 ≤ g54 := by
  have s := sumBound L pos
  have h : deficit 5 = 15 := by decide
  simp only [List.sum_cons, List.length_cons, List.map_cons, h] at deg rh abs inn
  omega

#print axioms twoFives
#print axioms localBound
#print axioms sumBound
#print axioms genera
#print axioms listGenera
#print axioms thresholds
#print axioms firstCase
end GonCount
