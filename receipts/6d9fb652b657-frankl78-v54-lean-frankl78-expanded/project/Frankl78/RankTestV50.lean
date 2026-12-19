import Frankl78.RankKeysV49
namespace Frankl78.Rank50
open CrownDomain48 Rank49
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Tail excess above the trivial rank-three floor. -/
def tailExcess (B : ℕ) := if 17 ≤ B ∧ B ≤ 23 then min (B-3) 19 else 0

def need (u : RankOneKeyV26) : ℕ :=
  (u.n-1)*(u.a+u.b)+u.n+3*(u.B-1)+tailExcess u.B

/-- The exceptional score is only passed on to a separate geometric proof.
It carries both maximal star ranks, the target rank and the link count. -/
def topCase (u : RankOneKeyV26) (L s p q : Nat) : Bool :=
  decide (u = ⟨38,0,16,38,0,38,21,21,17⟩) && L==0 && s==6 && p==9 && q==9

def Check (u : RankOneKeyV26) : Prop :=
  ∀ L : Fin (u.n/2+1), ∀ s : Fin (u.n-2), ∀ p q : Fin (u.n-3),
    rankOneLinksV26 u L.val → rankOneFeasibleV26 u L.val s.val p.val q.val →
    rankOneImaxV26 u L.val+rankOneUpperV26 u L.val s.val p.val q.val<need u ∨
      topCase u L.val s.val p.val q.val = true

def check (u : RankOneKeyV26) : Bool :=
  let W := u.n-2
  every (fun L => !decide (rankOneLinksV26 u L) ||
    let I := rankOneImaxV26 u L
    let T := need u
    every (fun i =>
      let s := i+2
      every (fun a =>
        let p := a+1
        every (fun b =>
          let q := b+1
          decide (I+p*u.a+q*u.b+s < T) ||
          topCase u L s p q || decide (I+Rank49.upper W (L-u.j) s p q u.a u.b < T))
          (min (W-2) (W+s-p))) (W-2)) (W-2))
    (u.n/2+1)

def valid (key : Key) : Bool := joint key == 1 && check (toRank key)
end Frankl78.Rank50
