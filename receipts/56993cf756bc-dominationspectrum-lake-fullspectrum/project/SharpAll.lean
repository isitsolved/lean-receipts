import SharpParts

/-! Closed formulas for the vertex labels and witnesses for all parameters. -/
namespace DMatch.Sharp
open Classical Graph
set_option autoImplicit false

/-- Prescribed matching and domination sizes, not claims of optimality. -/
def nu (d p q : Nat) :=
  if d=1 ∨ 2 ≤ q then d else if q=0 then (H d p + 1)/2 else H d p / 2

def gamma (d : Nat) := if d=1 then 1 else 2

def order (d p q : Nat) := 2 * nu d p q + q

/-- A total, explicit color algorithm. Actual vertex labels are evaluated only
at i < order d p q. -/
def labels (d p q : Nat) : Nat → Nat :=
  if d=1 ∨ 2 ≤ q then color d 1 (fun _ => 0) else
    let b := min p (d/2)
    let a := (d+b-1)/b
    color d b (stripe (d/b) a b d)

/-- The edge test does not depend on any counting or optimization predicate. -/
def edge (d p q : Nat) (x y : Fin (order d p q)) : Prop :=
  labels d p q x.val ≠ labels d p q y.val

def witness (d p q : Nat) : Graph (Fin (order d p q)) := multi _ (labels d p q)

variable {d p q : Nat}

/-- The final part size w equals a or a+1, and does not exceed the shift.
This covers the two parities without treating them as interchangeable. -/
theorem rounding (hd : 2 ≤ d) (hq : q ≤ 1) {a : Nat} (ha : 2 ≤ a) (ad : a ≤ d)
    (he : H d p = d+a) :
    let m := nu d p q
    let n := order d p q
    let w := n-d
    n = d+w ∧ a ≤ w ∧ w ≤ a+1 ∧ w ≤ m+q ∧ m = gamma d + gap d p q := by
  unfold order nu gamma gap
  rw [if_neg (show ¬(d=1 ∨ 2 ≤ q) by omega), if_neg (show d≠1 by omega),he]
  by_cases z : q = 0
  · subst q; simp only [if_true]; omega
  · have u : q=1 := by omega
    subst q; simp only [Nat.one_ne_zero,if_false,if_true]; omega

/-- The two small-deficiency branches and both exact optima. -/
theorem nearPerfect (hd : 2 ≤ d) (hp : 1 ≤ p) (hq : q ≤ 1) :
    Certificate (witness d p q) d p q (nu d p q) (gamma d) ∧
    nu d p q = gamma d + gap d p q := by
  let b := min p (d/2)
  let a := (d+b-1)/b
  let w := order d p q - d
  obtain ⟨_,bp,lo,lu,ad,hi,he⟩ := shape hd hp
  have ha : 2 ≤ a := Nat.le_trans lo lu
  have base : b*(d/b) ≤ d := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  obtain ⟨size,aw,_,width,eq⟩ := rounding hd hq ha ad he
  have s : Pieces d b w (stripe (d/b) a b d) := wider (stripes lo lu base hi) aw
  refine ⟨?_,eq⟩
  unfold witness labels
  rw [if_neg (show ¬(d = 1 ∨ 2 ≤ q) by omega)]
  exact build s (by omega) (by omega) (by omega) bp size rfl width (Or.inr hq)

theorem allCertificates (hd : 1 ≤ d) (hp : 1 ≤ p) (q : Nat) :
    Certificate (witness d p q) d p q (nu d p q) (gamma d) ∧
    nu d p q = gamma d + gap d p q := by
  by_cases bi : d=1 ∨ 2 ≤ q
  · constructor
    · unfold witness order labels nu gamma
      rw [if_pos bi,if_pos bi]
      exact bipartite hd hp q
    · unfold nu gamma gap
      rw [if_pos bi]
      rcases bi with z | big
      · subst d; simp [H_one hp]
      · rw [if_neg (show q ≠ 0 by omega),if_neg (show q ≠ 1 by omega)]
        split <;> omega
  · exact nearPerfect (by omega) hp (by omega)

theorem perfect (hd : 2 ≤ d) (hp : 1 ≤ p) : Attained d p 0 :=
  ⟨_,_,_,_,nearPerfect hd hp (by decide : 0 ≤ 1)⟩

theorem oneExposed (hd : 2 ≤ d) (hp : 1 ≤ p) : Attained d p 1 :=
  ⟨_,_,_,_,nearPerfect hd hp (by decide : 1 ≤ 1)⟩

theorem all (hd : 1 ≤ d) (hp : 1 ≤ p) (q : Nat) : Attained d p q :=
  ⟨_,_,_,_,allCertificates hd hp q⟩

end DMatch.Sharp
