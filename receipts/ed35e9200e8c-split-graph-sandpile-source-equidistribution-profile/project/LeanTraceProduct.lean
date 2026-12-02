import LeanColored
import LeanBoxes
import LeanTrace

/-! Convert the product of Gaussian factors indexed by differences of cumulative
states and physical capacities into the fixed-colour interval weights. -/
noncomputable section
open Finset SandpileAlgebra
open scoped BigOperators

namespace SplitSandpile

private def entry (cs : List Counts) (i : ℕ) : Counts := cs[i]?.getD (0,0)

private lemma prefix_delta (cs : List Counts) (i : ℕ) :
    prefixState cs (i+1) =
      ((prefixState cs i).1+(entry cs i).1, (prefixState cs i).2+(entry cs i).2) := by
  unfold prefixState entry
  rw [List.take_add_one]
  cases h : cs[i]? <;> simp

private lemma tri_choose (p : ℕ) : tri p = p.choose 2 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [tri, Nat.choose_succ_succ', ih]
    simp [Nat.add_comm]

private def preceding (prev : Option Counts) (cs : List Counts) : ℕ → Option Counts
  | 0 => prev
  | i+1 => some (entry cs i)

private def localColor (q : ℝ) : Order → Option Counts → Counts → ℝ
  | .cti, none, (p,b) => ctIntervals q 1 true 1 p b
  | .cti, some (u,v), (p,b) => ctIntervals q 1 false (u+v) p b
  | .itc, none, (p,b) => itIntervals q 1 1 p b
  | .itc, some (u,_), (p,b) => itIntervals q 1 u p b

private def localWalk (f : Option Counts → Counts → ℝ) (prev : Option Counts) : List Counts → ℝ
  | [] => 1
  | c::cs => f prev c * localWalk f (some c) cs

private lemma local_product (f : Option Counts → Counts → ℝ) (prev : Option Counts)
    (cs : List Counts) :
    (∏ i : Fin cs.length, f (preceding prev cs i.val) (entry cs i.val)) = localWalk f prev cs := by
  induction cs generalizing prev with
  | nil => simp [localWalk]
  | cons c cs ih =>
    change (∏ i : Fin (cs.length+1), f (preceding prev (c::cs) i.val) (entry (c::cs) i.val)) = _
    rw [Fin.prod_univ_succ,localWalk,←ih (some c)]
    apply congrArg₂ (·*·)
    · rfl
    · apply prod_congr rfl
      intro i _
      have he : preceding prev (c::cs) (i.val+1) = preceding (some c) cs i.val := by
        cases i.val <;> rfl
      change f (preceding prev (c::cs) (i.val+1)) (entry cs i.val) = _
      rw [he]

private lemma local_cti (q : ℝ) (prev : Option Counts) (cs : List Counts) :
    localWalk (localColor q .cti) prev cs =
      fixedCT q 1 prev.isNone (prev.elim 1 fun c => c.1+c.2) cs := by
  induction cs generalizing prev with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p,b⟩ := c
    cases prev <;> simp [localWalk,localColor,fixedCT,ih]

private lemma local_itc (q : ℝ) (prev : Option Counts) (cs : List Counts) :
    localWalk (localColor q .itc) prev cs = fixedIT q 1 (prev.elim 1 Prod.fst) cs := by
  induction cs generalizing prev with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p,b⟩ := c
    cases prev <;> simp [localWalk,localColor,fixedIT,ih]

def shapeFactor (q : ℝ) (o : Order) (a : ℕ → Counts) (i : ℕ) : ℝ :=
  q^((a (i+1)).1-(a i).1).choose 2 *
  qMult q ((shapeCap o a (i+1)).1-(shapeCap o a i).1) ((a (i+1)).1-(a i).1) *
  qMult q ((shapeCap o a (i+1)).2-(shapeCap o a i).2) ((a (i+1)).2-(a i).2)

private lemma factor_local (q : ℝ) (o : Order) (cs : List Counts) (i : ℕ) :
    shapeFactor q o (prefixState cs) i =
      localColor q o (preceding none cs i) (entry cs i) := by
  cases i with
  | zero =>
    have hd := prefix_delta cs 0
    cases he : entry cs 0 with
    | mk p b =>
      rw [he] at hd
      have hz : prefixState cs 0 = (0,0) := by simp [prefixState]
      rw [hz] at hd
      cases o <;> (simp [shapeFactor,shapeCap,profileCaps,hz,hd,preceding,localColor,
        ctIntervals,itIntervals,activeWeight,tri_choose, add_comm]; try ring)
  | succ i =>
    have h1 := prefix_delta cs i
    have h2 := prefix_delta cs (i+1)
    generalize e0 : entry cs i = d at h1 ⊢
    obtain ⟨u,v⟩ := d
    generalize e1 : entry cs (i+1) = e at h2 ⊢
    obtain ⟨p,b⟩ := e
    rw [h1] at h2
    generalize base : prefixState cs i = s0 at h1 h2
    obtain ⟨r,s⟩ := s0
    have dc : (prefixState cs (i+1+1)).1-(prefixState cs (i+1)).1=p := by rw [h2,h1]; dsimp; omega
    have di : (prefixState cs (i+1+1)).2-(prefixState cs (i+1)).2=b := by rw [h2,h1]; dsimp; omega
    cases o with
    | cti =>
      have wc : (shapeCap .cti (prefixState cs) (i+1+1)).1-(shapeCap .cti (prefixState cs) (i+1)).1=u+v := by
        simp only [shapeCap,profileCaps,h1,h2,base]; omega
      have wi : (shapeCap .cti (prefixState cs) (i+1+1)).2-(shapeCap .cti (prefixState cs) (i+1)).2=p := by
        simp only [shapeCap,profileCaps,h1,h2,base]; omega
      simp [shapeFactor,wc,wi,dc,di,preceding,e0,localColor,ctIntervals,activeWeight,tri_choose]
    | itc =>
      have wc : (shapeCap .itc (prefixState cs) (i+1+1)).1-(shapeCap .itc (prefixState cs) (i+1)).1=u+b := by
        simp only [shapeCap,profileCaps,h1,h2,base]; omega
      have wi : (shapeCap .itc (prefixState cs) (i+1+1)).2-(shapeCap .itc (prefixState cs) (i+1)).2=u := by
        simp only [shapeCap,profileCaps,h1,h2,base]; omega
      simp [shapeFactor,wc,wi,dc,di,preceding,e0,localColor,itIntervals,activeWeight,tri_choose]
      ring

theorem prefix_product_cti (q : ℝ) (cs : List Counts) :
    (∏ i : Fin cs.length, shapeFactor q .cti (prefixState cs) i) = fixedCT q 1 true 1 cs := by
  simp only [factor_local,local_product,local_cti]
  rfl

theorem prefix_product_itc (q : ℝ) (cs : List Counts) :
    (∏ i : Fin cs.length, shapeFactor q .itc (prefixState cs) i) = fixedIT q 1 1 cs := by
  simp only [factor_local,local_product,local_itc]
  rfl

end SplitSandpile


