import N18.Triple.Greedy
import N18.Triple.Chord

/-! # Cut coordinates between consecutive subset sums -/
namespace N18.Triple
noncomputable section
set_option maxHeartbeats 1000000

def token (o : Order) (a : ℕ) : Vec :=
  let x := coords weights (seq o 0)
  let y := coords weights (seq o 1)
  let f := place o (min x a) (min y (a-x)) (a-(x+y))
  (f 0,f 1,f 2)

theorem token_mem (o : Order) (a : ℕ) : token o a ∈ corners a := by
  fin_cases o <;> simp [token,corners,place,weights,coords,seq]

theorem val_min (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (val_le.mpr h)]

theorem token_eq (o : Order) (a : ℕ) : scaled (token o a) = corner o (val a) := by
  have eq (f : Idx → ℕ) : coords (f 0,f 1,f 2) = f := by
    funext i
    fin_cases i <;> rfl
  funext i
  let x := coords weights (seq o 0)
  let y := coords weights (seq o 1)
  let g := place o (min x a) (min y (a-x)) (a-(x+y))
  change val (coords (g 0,g 1,g 2) i) = _
  rw [eq g]
  simp only [g,x,y,corner,W,scaled,place]
  split_ifs <;> simp only [val_min,val_sub,val_add]

def Between (l r x : ℝ) := r ≤ x ∨ x ≤ l

def Straight (a b : ℝ) : Prop :=
  ∀ o, Between a b (W (seq o 0)) ∧ Between a b (W (seq o 0)+W (seq o 1))

variable {l r x y t : ℝ}

theorem hinge_line (h : Between l r x) (hl : l ≤ r) (ht : 0 ≤ t) (hu : t ≤ 1) :
    max ((1-t)*l+t*r-x) 0 = (1-t)*max (l-x) 0 + t*max (r-x) 0 := by
  rcases h with h|h
  · rw [max_eq_right (by nlinarith : (1-t)*l+t*r-x ≤ 0),
      max_eq_right (sub_nonpos.mpr (hl.trans h)),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (by nlinarith : 0 ≤ (1-t)*l+t*r-x),
      max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr (h.trans hl))]
    ring

theorem head_line (h : Between l r x) (hl : l ≤ r) (ht : 0 ≤ t) (hu : t ≤ 1) :
    min x ((1-t)*l+t*r) = (1-t)*min x l + t*min x r := by
  have e (a) : min x a = a - max (a-x) 0 := by
    simp only [min_def,max_def]
    split_ifs <;> linarith
  rw [e,e,e,hinge_line h hl ht hu]
  ring

theorem middle_line (h : Between l r x) (h' : Between l r (x+y)) (hy : 0 ≤ y)
    (hl : l ≤ r) (ht : 0 ≤ t) (hu : t ≤ 1) :
    min y (max ((1-t)*l+t*r-x) 0) =
      (1-t)*min y (max (l-x) 0) + t*min y (max (r-x) 0) := by
  have e (a) : min y (max (a-x) 0) = max (a-x) 0 - max (a-(x+y)) 0 := by
    simp only [min_def,max_def]
    split_ifs <;> linarith
  rw [e,e,e,hinge_line h hl ht hu,hinge_line h' hl ht hu]
  ring

theorem corner_line (o : Order) (h : Straight l r) (hl : l ≤ r) (ht : 0 ≤ t) (hu : t ≤ 1) :
    corner o ((1-t)*l+t*r) = (1-t) • corner o l + t • corner o r := by
  obtain ⟨ha,hb⟩ := h o
  have hy : 0 ≤ W (seq o 1) := val_pos _
  funext i
  simp only [corner,place,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs
  · exact head_line ha hl ht hu
  · exact middle_line ha hb hy hl ht hu
  · exact hinge_line hb hl ht hu

def Pass (p : ℝ) (u : Direction) (a : ℝ) (b : R3) (m : ℝ) : Prop :=
  ∀ o, average p u (corner o a) b + m^2 ≤ budget (corner o a) b

def Sufficient (p : ℝ) (u : Direction) (v : R3) :=
  Supports v (fun y b => average p u y b ≤ budget y b)

def Safe (l r : ℝ) (b d : R3) (m n : ℝ) : Prop :=
  ∀ o, (d-b) ⬝ᵥ (corner o r-corner o l) ≤ (m+n)^2

theorem interpolate {p m n : ℝ} {u : Direction} {v b d : R3}
    (hv : Box v) (hl : l ≤ mass v) (hr : mass v ≤ r) (hlt : l < r)
    (hc : Straight l r) (hs : Safe l r b d m n) (hp : Pass p u l b m) (hq : Pass p u r d n) :
    Sufficient p u v := by
  let t := (mass v-l)/(r-l)
  have hd := sub_pos.mpr hlt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hu : t ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hr _)
  have he : (1-t)*l+t*r = mass v := by unfold t; field_simp; ring
  apply supports_of_corners (b:=(1-t) • b + t • d) hv
  intro o
  have ha := along (hp o) (hq o) (hs o) ht hu
  rw [← corner_line o hc hlt.le ht hu,he] at ha
  exact ha

#print axioms interpolate
end
end N18.Triple

