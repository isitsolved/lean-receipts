import N18.Triple.Geometry

/-! # A polygon covering one closed interval of tilts -/
namespace N18.Triple
open Quadrature Quadrature.Exact
noncomputable section

def reaches (r : ℕ) (x : Point) : List Point → Bool
  | [] => false
  | y :: ys => link dim x y && (y.1 == r || reaches r y ys)

def arc (l r : ℕ) : List Point → Bool
  | [] => false
  | x :: xs => x.1 == l && reaches r x xs

theorem reaches_bound {r : ℕ} {x : Point} {xs : List Point}
    {F : ℝ → ℝ → ℝ} {B t h : ℝ} (hf : Under F)
    (hok : reaches r x xs = true)
    (hb : ∀ p ∈ x::xs, F (val p.1) (val p.2) ≤ B)
    (he : t^2+h^2 ≤ 1) (hh : 0 ≤ h) (hl : val x.1 ≤ t) (hr : t ≤ val r) :
    F t h ≤ B := by
  induction xs generalizing x with
  | nil => simp [reaches] at hok
  | cons y ys ih =>
    simp only [reaches,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    have hxy := link_sound (by decide : 0 < dim) hok.1
    rcases le_or_gt t (val y.1) with hy|hy
    · obtain ⟨u,v,hu,hv,hs,ht,hh'⟩ := hxy.spans he hl hy
      have ha := hf (val x.1) (val x.2) (val y.1) (val y.2) u v h
        (val_pos _) (val_pos _) (val_pos _) (val_pos _) hu hv hs hh hh'
      change u*val x.1+v*val y.1=t at ht
      rw [ht] at ha
      linarith only [ha,mul_le_mul_of_nonneg_left (hb x (by simp)) hu,
        mul_le_mul_of_nonneg_left (hb y (by simp)) hv,congrArg (· * B) hs]
    · have hyr : y.1 ≠ r := by rintro e; rw [e] at hy; exact (not_lt.mpr hr) hy
      exact ih (hok.2.resolve_left hyr) (fun p hp => hb p (List.mem_cons_of_mem _ hp)) hy.le

theorem arc_bound {l r : ℕ} {xs : List Point} {F : ℝ → ℝ → ℝ} {B t h : ℝ}
    (hf : Under F) (hok : arc l r xs = true)
    (hb : ∀ p ∈ xs, F (val p.1) (val p.2) ≤ B)
    (he : t^2+h^2 ≤ 1) (hh : 0 ≤ h) (hl : val l ≤ t) (hr : t ≤ val r) :
    F t h ≤ B := by
  cases xs with
  | nil => simp [arc] at hok
  | cons x xs =>
    simp only [arc,Bool.and_eq_true,beq_iff_eq] at hok
    exact reaches_bound hf hok.2 hb he hh (by rwa [hok.1]) hr

#print axioms arc_bound
end
end N18.Triple
