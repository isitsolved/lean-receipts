import StairCount

namespace Stair
open Finset
set_option maxHeartbeats 5000000
variable {q r h : ℕ} {s t : Profile}

def legs (a b : ℕ) : Profile := fun c => if c then b else a

theorem core_unique (he : core s = core t) : s=t := by
  funext c
  have h (j : ℕ) : j<s c ↔ j<t c := by
    simpa only [core_mem,Nat.zero_add] using
      (show (c,0,j) ∈ core s ↔ (c,0,j) ∈ core t by rw [he])
  have := h (s c)
  have := h (t c)
  omega

theorem sq_critical (h : ℕ) :
    Critical ((h+1)*(h+1)+h) (2*(h+1)-1) (legs (h+1) (h+1)) := by
  constructor
  · simp [corners,legs];omega
  · simp only [bill,legs,if_true,Bool.false_eq_true,if_false]
    nlinarith [double_tri (h+1)]

theorem sq_critical_unique (ht : Critical ((h+1)*(h+1)+h) (2*(h+1)-1) t) :
    t = legs (h+1) (h+1) := by
  have hs := ht.rank
  have hb := ht.size
  unfold bill at hb
  unfold corners at hs
  have he : t false + t true = 2*(h+1) := by omega
  have hh := congrArg (fun n : ℕ => n*n) he
  simp only at hh
  have h₁ := double_tri (t false)
  have h₂ := double_tri (t true)
  have hf : t false=t true := by
    rcases Nat.le_total (t false) (t true) with hle|hle
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd] at h₂ hh he hb ⊢
      have hd' : d*d=0 := by linarith only [hh,he,hb,h₁,h₂]
      nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd] at h₁ hh he hb ⊢
      have hd' : d*d=0 := by linarith only [hh,he,hb,h₁,h₂]
      nlinarith
  funext c
  cases c <;> simp [legs] <;> omega

theorem prod_critical (h : ℕ) : Critical (h*(h+1)+h) (2*h) (legs h (h+1)) ∧
    Critical (h*(h+1)+h) (2*h) (legs (h+1) h) := by
  constructor <;> constructor
  all_goals simp [corners,bill,legs,tri]
  all_goals nlinarith [double_tri h]

theorem prod_critical_cases (ht : Critical (h*(h+1)+h) (2*h) t) :
    t=legs h (h+1) ∨ t=legs (h+1) h := by
  have hs := ht.rank
  have hb := ht.size
  unfold bill at hb
  unfold corners at hs
  have hh := congrArg (fun n : ℕ => n*n) hs
  simp only at hh
  have h₁ := double_tri (t false)
  have h₂ := double_tri (t true)
  rcases Nat.le_total (t false) (t true) with hle|hle
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd] at h₂ hh hs hb
    have hd' : d*d=1 := by linarith only [hh,hs,hb,h₁,h₂]
    have hd'' : d=1 := by nlinarith
    left
    funext c
    cases c <;> simp [legs] <;> omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd] at h₁ hh hs hb
    have hd' : d*d=1 := by linarith only [hh,hs,hb,h₁,h₂]
    have hd'' : d=1 := by nlinarith
    right
    funext c
    cases c <;> simp [legs] <;> omega

theorem square_added (h : ℕ) :
    countD (@Additional ((h+1)*(h+1)+h) (2*(h+1)-1)) = 2*(2*h*h+h+1) := by
  let q := (h+1)*(h+1)+h
  let r := 2*(h+1)-1
  have hh : @Additional q r = OfCore q r (legs (h+1) (h+1)) := by
    funext x y
    apply propext
    rw [additional_iff]
    constructor
    · rintro ⟨t,ht,hx⟩
      rw [sq_critical_unique ht] at hx
      exact hx
    · intro hx
      exact ⟨_,sq_critical h,hx⟩
  rw [hh,ofcore_card (square_budget (by omega : h<h+1)) (sq_critical h)]
  change 2*(extraPairs (h+1) (h+1)).card = _
  rw [square_extra]

theorem product_added (h : ℕ) (hp : 1 ≤ h) :
    countD (@Additional (h*(h+1)+h) (2*h)) + 4*h = 8*h*h+4 := by
  let q := h*(h+1)+h
  let r := 2*h
  have he (x y : Vertex q r) : Additional x y ↔
      OfCore q r (legs h (h+1)) x y ∨ OfCore q r (legs (h+1) h) x y := by
    rw [additional_iff]
    constructor
    · rintro ⟨t,ht,hx⟩
      rcases prod_critical_cases ht with e|e
      · rw [e] at hx;exact Or.inl hx
      · rw [e] at hx;exact Or.inr hx
    · rintro (hx|hx)
      · exact ⟨_,(prod_critical h).1,hx⟩
      · exact ⟨_,(prod_critical h).2,hx⟩
  have hd (x y : Vertex q r) (h₁ : OfCore q r (legs h (h+1)) x y)
      (h₂ : OfCore q r (legs (h+1) h) x y) : False := by
    have eq := core_unique (h₁.1.symm.trans h₂.1)
    have := congrFun eq false
    simp [legs] at this
  have hb := product_budget (le_refl h)
  rw [count_union he hd,ofcore_card hb (prod_critical h).1,ofcore_card hb (prod_critical h).2]
  simp only [legs,if_true,Bool.false_eq_true,if_false]
  nlinarith [product_extra h hp]

theorem square_edge_difference (h : ℕ) :
    countH ((h+1)*(h+1)+h) - countH ((h+2)*(h+2)+h) = 2*h*h+h+1 := by
  unfold countH
  rw [partition_edges (square_table (by omega : h<h+1)) (square_vertex (by omega)),
    stable_card (square_table (by omega : h<h+2)) (square_vertex (by omega)) (square_gap (by omega)),
    square_added]
  omega

theorem product_edge_difference (h : ℕ) (hp : 1 ≤ h) :
    countH (h*(h+1)+h) - countH ((h+1)*(h+1+1)+h) = 4*h*h-2*h+2 := by
  unfold countH
  rw [partition_edges (product_table (le_refl h)) (product_vertex (le_refl _)),
    stable_card (product_table (by omega : h≤h+1)) (product_vertex (by omega)) (product_gap (by omega))]
  have hh := product_added h hp
  have hl : 2*h ≤ 4*h*h := by nlinarith
  have he : 8*h*h = 2*(4*h*h) := by ring
  omega

#print axioms square_edge_difference
#print axioms product_edge_difference
end Stair

