import Frankl78.CrownPositiveScalarV27
namespace Frankl78.Rank49
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && every f i

def greedy (W M s t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, c =>
    let v := rankCountV26 W M s t (i+1)
    if c ≤ v then (i+1)*c else (i+1)*v + greedy W M s t i (c-v)

def upper (W M s p q a b : Nat) :=
  min (greedy W M s q p a) (greedy W M s s p a) +
  min (greedy W M s p q b) (greedy W M s s q b) + s

def check (u : RankOneKeyV26) : Bool :=
  let W := u.n-2
  every (fun L => !decide (rankOneLinksV26 u L) ||
    let I := rankOneImaxV26 u L
    let T := rankOneNeedV27 u
    every (fun i =>
      let s := i+2
      every (fun a =>
        let p := a+1
        every (fun b =>
          let q := b+1
          decide (I+p*u.a+q*u.b+s < T) ||
          decide (I+upper W (L-u.j) s p q u.a u.b < T))
          (min (W-2) (W+s-p))) (W-2)) (W-2))
    (u.n/2+1)
end Frankl78.Rank49
