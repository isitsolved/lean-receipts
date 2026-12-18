import Std
set_option autoImplicit false
namespace SixData
set_option maxHeartbeats 6000000
def rows : List (Nat × Nat × Nat × Nat × Nat) :=
  [(157,3,3,73,73),(659,5,11,1057,151),(739,4,3,273,13),
   (223,6,3,171,19),(397,10,13,2979,331)]
def primeCheck (p : Nat) := 1 < p && (List.range p).all fun d =>
  d < 2 || p%d != 0
def avoid (u r : Nat) : Bool := u%r != 0 && (u^2-1)%r != 0
def primes : List Nat := [3,5,7,11,13,19]
def aux : List Nat := [283,941]

theorem checks :
    (primeCheck 47 && (rows.all fun (n,d,l,m,r) =>
      primeCheck n && primeCheck r && primes.contains l && m%r == 0 &&
      avoid 2 r && avoid n r && aux.all (fun p => avoid p r) &&
      (2^(6*d))%47 != 1 && (2^(6*d))%47 != 46)) = true := by decide +kernel

theorem conductors :
    (aux.all fun p => primeCheck p && (p-1)%47 == 0 &&
       primes.all fun l => (l^((p-1)/47)) % p != 1 &&
                            (l^(2*((p-1)/47))) % p != 1) = true := by decide +kernel

theorem threshold (size fibres bad mass : Nat)
    (pos : 0 < size) (index : 47*fibres=size)
    (support : bad ≤ 2*fibres) (span : mass ≤ 18*bad) : mass < size := by omega

theorem noCollision (i : Fin 47) (hi : i.val ≠ 0) : (2*i.val)%47 ≠ 0 := by
  revert hi i
  decide +kernel

#print axioms checks
#print axioms conductors
#print axioms threshold
#print axioms noCollision
end SixData
