import Turn
namespace Cho
variable {n k : Nat}
def reflect (p : H n k) := (mirror n k).go p
@[simp] theorem reflect_reflect (p : H n k) : reflect (reflect p) = p := (mirror n k).twice p
theorem reflect_val (p : H n k) : val (reflect p) = (val p).sw := mirror_law n k p
theorem sameDown (p r : H n k) : downs p=downs r := by
  have := lengthH p; have := lengthH r; omega
theorem expandW (x : W) : x = ⟨x.a,x.c,x.w⟩ := rfl
def lower (p : H n k) := mass (val p)<downs p ∨
    (mass (val p)=downs p ∧ 2*(val p).w<deg k (downs p))
instance (p : H n k) : Decidable (lower p) := by unfold lower; infer_instance
theorem lower_m (p : H n k) : lower (reflect p) ↔ lower p := by
  simp [lower,reflect_val,mass,W.sw,sameDown (reflect p) p,Nat.add_comm]
theorem lower_dm (p : H n k) : lower (dual (reflect p)) ↔ lower (dual p) := by
  have u := reciprocity (reflect p)
  rw [reflect_val,sameDown (reflect p) p] at u
  have t := reciprocity p
  unfold lower mass
  rw [sameDown (dual (reflect p)) p,sameDown (dual p) p]
  simp only [W.sw] at u; omega
theorem separated (p : H n k) (v : lower p) : ¬lower (dual p) := by
  have t := reciprocity p
  unfold lower mass at *
  rw [sameDown (dual p) p]; omega
theorem middle (p : H n k) (a : ¬lower p) (b : ¬lower (dual p)) :
    val (dual p) = (val p).sw := by
  have t := reciprocity p
  unfold lower mass at *
  rw [sameDown (dual p) p] at b
  rw [expandW (val (dual p)),W.sw]
  congr 1 <;> omega
def symmH (p : H n k) :=
  if lower p then reflect p else if lower (dual p) then dual (reflect (dual p)) else dual p
theorem commute (p : H n k) : symmH (dual p)=dual (symmH p) := by
  by_cases a : lower p
  · simp [symmH,a,separated p a]
  · simp [symmH,a]; split <;> simp
theorem symm_val (p : H n k) : val (symmH p) = (val p).sw := by
  unfold symmH; split
  · exact reflect_val _
  split
  · have u := reciprocity (reflect (dual p))
    rw [reflect_val,sameDown (reflect (dual p)) p] at u
    have := reciprocity p
    simp only [W.sw] at u
    rw [expandW (val (dual (reflect (dual p)))),W.sw]; congr 1 <;> omega
  · apply middle <;> assumption
theorem symm_twice (p : H n k) : symmH (symmH p)=p := by
  by_cases a : lower p
  · simp [symmH,lower_m,a]
  by_cases b : lower (dual p)
  · have e : symmH p = dual (reflect (dual p)) := by simp [symmH,a,b]
    rw [e,commute]
    simp [symmH,lower_m,b]
  · simp [symmH,a,b]
end Cho
