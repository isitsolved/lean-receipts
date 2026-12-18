import Std
set_option autoImplicit false
namespace RayCheck
set_option maxHeartbeats 6000000
def rows : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(157,3,3,73,78,2),(659,5,11,1057,329,2),(739,4,3,273,738,1),
   (223,6,3,171,222,1),(397,10,13,2979,396,1)]

theorem orders :
    (rows.all fun (n,d,p,m,a,b) => a*b == n-1 &&
      p^a%n == 1 && (List.range a).all (fun i => i==0 || p^i%n != 1) &&
      Nat.gcd b (2^d-1) == 1 && Nat.gcd m 47 == 1 &&
      (2^d-1)%n != 0 && p^6%283 != 1 && p^20%941 != 1) = true := by
  decide +kernel

theorem scalar (e : Nat) (he : 0 < e) (h : e ∣ 2) (odd : e % 2 = 1) : e=1 := by
  have t : e ≤ 2 := Nat.le_of_dvd (by decide) h
  omega

theorem pairs : ∀ i : Fin 47, i.val ≠ 0 →
    (2*i.val)%47 ≠ 0 := by decide +kernel

#print axioms orders
#print axioms scalar
#print axioms pairs
end RayCheck
