import CapWhole101
import CapLoad101
import CapGeometry101
/-!
# Counterexamples give honest finite site records with uniform mark tails

The scale is chosen dyadically, not by a rounded square root. The boards
retain exact common finite realizations, without needing a limiting field
of coordinates. The sequence can be thinned so the side grows at least
linearly without changing a single UI threshold.
-/
namespace CapCanvas101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapProduct101
  CapSquare101 CapSite101 CapInteger101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v} {e : Entry V I R}
  {a b root : Tag} {T U : Tile R} {x : V} {z : Site} {i j : Role}

open CapLoad101 CapGeometry101 CapOwners101 CapOrder101

structure Series (V I R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] where
  B : Nat → Board V I
  S : Nat → Nat
  K : Nat
  η : R
  X : Nat → V → R
  Y : Nat → V → R
  W : Nat → I → R×R
  pos : 0<η
  constant : 0<K
  grows : ∀ n,n+1≤S n
  finite : ∀ n,CapLoad101.Bounds (B n) (S n) K
  ui : CapLoad101.LimitUI B S
  realized : ∀ n,CapGeometry101.Faithful η (B n) (X n) (Y n) (W n)

variable {seq : Nat → Instance V I R η A D d m₀}
  {idx : Nat → Nat} {roots : Nat → Root (Entry V I R)}

def row (n : Nat) := 4*((n+1)*(n+1))

theorem row_grows {n k : Nat} (h : row n+1≤4*4^k) : n+1≤2^k := by
  rw [side_id] at h
  unfold row at h
  apply Nat.mul_self_le_mul_self_iff.mp
  omega

theorem convert (ha : Accumulates R) (hη : 0<η)
    (ht : RealTail seq idx roots) (hu : UI seq idx roots) :
    Nonempty (Series V I R) := by
  have hd (r:Nat) : ∃ k,4^k≤(roots r).occ ∧ (roots r).occ≤4*4^k :=
    depth (by have := ht.grows r;omega)
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice hd
  let z := fun n => seq (idx (row n))
  let r := fun n => roots (row n)
  let l := fun n => j (row n)
  let p := fun n => (z n).prep
  let E := fun n => (r n).tag
  have he (n:Nat) : (p n).Admissible (stage D d m₀ (row n)) (E n) :=
    (ht.exactRoot (row n)).1
  have hx (n:Nat) : (r n).occ=(p n).H (E n).2 :=
    congrArg Root.occ (ht.exactRoot (row n)).2
  have h₁ (n:Nat) : 4^(l n)≤(p n).H (E n).2 := by
    rw [←hx n];exact (hj (row n)).1
  have h₂ (n:Nat) : (p n).H (E n).2≤4*4^(l n) := by
    rw [←hx n];exact (hj (row n)).2
  refine ⟨⟨(fun n => board (p n) (E n) (l n)),(fun n => 2^(l n)),K D d,η,
    (fun n => (z n).view.X),
    (fun n => ordinate (tile (p n).J 0 (E n).2) (l n) (z n).view.X (z n).view.Y),
    (fun n i => amplify (tile (p n).J 0 (E n).2) (l n) ((z n).view.w i)),
    hη,kpos D d,fun n => row_grows (Nat.le_trans (ht.grows (row n)) (hj (row n)).2),
    (fun n => bounds ha (he n) (h₁ n) (h₂ n)),?_,(fun n => faithful (he n) (l n))⟩⟩
  intro q
  obtain ⟨b,hb⟩ := hu (4*q)
  refine ⟨b,fun n s hs => ?_⟩
  have hq := receipt ha (he n) (l n) b s hs
  have h₃ : 4*q*overload (p n) b (l n) (E n).2 ≤ (r n).occ :=
    hb (row n) (l n) (hj (row n)).2
  have h₄ := Nat.le_trans (Nat.mul_le_mul_left (4*q) hq) (Nat.le_trans h₃ (hj (row n)).2)
  rw [side_id,Nat.mul_assoc] at h₄
  exact Nat.le_of_mul_le_mul_left h₄ (by decide : 0<4)

theorem series (hn : PositiveRoots R) (ha : Accumulates R) (hc : Complete R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length) :
    Nonempty (Series V I R) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hη,_,_,_,_,_,ht,hu⟩ := CapWhole101.pixels hn ha hc hδ hδ' large
  exact convert ha hη ht hu

end
end CapCanvas101
