import Std
namespace Block
set_option autoImplicit false
def n : Nat := 34512896
def big : Nat := 27411471
def other : Nat := 6298291
def short : List Nat := [173332,1895,564161,425,55684,4602,363,2370,204,1,2,3,7]
def ls : List Nat := [big,other,173332,1895,564161,425,55684,4602,363,2370,204]
  ++ List.replicate 39 1 ++ List.replicate 5 2 ++ List.replicate 7 3 ++ List.replicate 4 7

theorem data : ls.sum=n ∧ ls.length=66 ∧ Nat.gcd big n=1 ∧
    Nat.gcd big other=19 ∧
    (short.all fun x => 3 % (Nat.gcd big x) == 0) = true ∧
    (short.all fun x => x % 19 != 0) = true := by decide +kernel

theorem isolate : (ls.filter (fun x => x%11 == 0)) = [363] ∧
    (ls.filter (fun x => x%25 == 0)) = [425] := by decide +kernel

theorem shared (s x : Nat) (hs : 1 < s) (a : s ∣ big) (b : s ∣ x)
    (h : x = other ∨ x ∈ short) : s=3 ∨ s=19 := by
  have g : s ∣ Nat.gcd big x := Nat.dvd_gcd a b
  rcases h with rfl|e
  · rw [data.2.2.2.1] at g
    have le := Nat.le_of_dvd (by decide : 0 < 19) g
    have t : ∀ i : Fin 20, 1 < i.val → i.val ∣ 19 → i.val=19 := by decide +kernel
    exact Or.inr (t ⟨s,by omega⟩ hs g)
  · have c := List.all_eq_true.mp data.2.2.2.2.1 x e
    have f : s ∣ 3 := Nat.dvd_trans g (Nat.dvd_of_mod_eq_zero (by simpa using c))
    have st := Nat.le_of_dvd (by decide : 0 < 3) f
    by_cases t : s=2
    · subst s; omega
    · omega

theorem reject (k : Nat) (div : k ∣ n)
    (a : (3 ≤ k ∧ big*k ≤ 3*n) ∨ (19 ≤ k ∧ (big+other)*k ≤ 19*n)) : False := by
  unfold n at div
  unfold big other n at a
  have h : k=3 ∨ k=19 := by omega
  rcases h with rfl|rfl <;> omega

theorem sign : (n-4074)/2 % 2 = 1 ∧
    n-4074 = 2*17254411 ∧ 73*n = 2519441408 := by decide +kernel

theorem cosets : 200*n < (n-1)*(n-2) ∧ 100*n < n*(n-1)/2 ∧
    100 * (n/2)^2 < 26*(n-2)*(n-3) ∧
    25*100 < n-2 ∧ 100*n < 2^33 := by decide +kernel

theorem lower (degree genus : Nat) (hi : 100*n ≤ degree)
    (rh : 20*(2*genus+2*degree) ≥ 42*degree+40) : 49025813 < genus := by
  unfold n at hi
  omega
#print axioms data
#print axioms isolate
#print axioms shared
#print axioms reject
#print axioms sign
#print axioms cosets
#print axioms lower
end Block
