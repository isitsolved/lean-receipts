import N18.Triple.Integer
import N18.Triple.Corners

/-! # Trapezoid sums and the comparison with the reserved budget -/
namespace N18.Triple
open Quadrature Quadrature.Exact
noncomputable section
set_option maxHeartbeats 1000000

theorem scan_le (F : ℝ → ℝ → ℝ) (f : Atom → ℕ) (g : Point → Atom)
    (hg : ∀ p, (g p).z = p.1)
    (hf : ∀ p : Point, p.1 ≤ dim → (unit:ℝ)*F (val p.1) (val p.2) ≤ f (g p))
    {x : Point} {xs : List Point} (h : chain (point dim x) (xs.map (point dim))) :
    (2*dim*unit:ℝ) * area F (point dim x) (xs.map (point dim)) ≤
      (scan f (g x) (xs.map g):ℝ) := by
  induction xs generalizing x with
  | nil => simp [scan,area]
  | cons y ys ih =>
    have hxy : x.1 < y.1 := val_lt.mp h.1.1
    have hy : y.1 ≤ dim := val_le.mp ((chain_le h.2).trans_eq val_dim.symm)
    have hp := add_le_add (hf x (hxy.le.trans hy)) (hf y hy)
    have hw := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (y.1-x.1))
    rw [List.map_cons,List.map_cons,area,scan,mul_add]
    change _ ≤ (↑(((g y).z-(g x).z)*(f (g x)+f (g y))+scan f (g y) (ys.map g):ℕ):ℝ)
    rw [Nat.cast_add]
    refine add_le_add ?_ (ih h.2)
    rw [hg,hg,Nat.cast_mul,Nat.cast_add]
    refine le_trans (le_of_eq ?_) hw
    rw [Nat.cast_sub hxy.le]
    change 2*(dim:ℝ)*unit * ((val y.1 - val x.1) *
      (F (val x.1) (val x.2) + F (val y.1) (val y.2)) / 2) = _
    simp only [val,Exact.read]
    have hd : (dim:ℝ) ≠ 0 := by norm_num [dim]
    field_simp

theorem dot_scaled (v b : Vec) :
    scaled v ⬝ᵥ scaled b = (cross v b:ℝ) / ((dim:ℝ)*dim) := by
  change _ = ((v.1*b.1+(v.2.1*b.2.1+v.2.2*b.2.2):ℕ):ℝ)/_
  simp [dotProduct,Fin.sum_univ_succ,scaled,coords,val,Exact.read]
  ring

theorem gap_scaled (v w : Vec) (h₁ : v.1 ≤ w.1) (h₂ : v.2.1 ≤ w.2.1) (h₃ : v.2.2 ≤ w.2.2) :
    scaled (gap w v) = scaled w-scaled v := by
  funext i
  fin_cases i <;> simp [scaled,gap,coords,val,Exact.read,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,sub_div]

theorem Cut.budget_eq {d : Cut} (h : d.Valid) :
    budget (scaled d.v) (scaled d.b) - val d.m ^ 2 =
      (((dim*(dim-d.a):ℕ):ℝ) - ↑(cross (gap weights d.v) d.b+d.m*d.m:ℕ)) /
        ((dim:ℝ)*dim) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.2.2.2
  rw [budget,Cut.mass_eq h,dotProduct_comm,W,← gap_scaled _ _ h₁ h₂ h₃,dot_scaled,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub h.2.1]
  norm_num [val,Exact.read,dim]
  ring

theorem checked_row {r : Rule} (h : Certified r) {z : Mesh} (hz : z.Valid)
    {d : Cut} (hd : d.Valid) {t : Point} (hc : check law r z d t = true) :
    estimate z h.grid (val d.c) (scaled d.v) (scaled d.b) (val d.s) (val t.1) (val t.2) ≤
      2*r.n*(budget (scaled d.v) (scaled d.b) - val d.m^2) := by
  let f := addend r t
  let g := atom law (2*r.n) d
  let k := 4*r.n*21000000000000000000000000000
  let m := scan f (g z.start) (z.more.map g)
  have hw := Nat.le_of_ble_eq_true hc
  change m+k*(cross (gap weights d.v) d.b+d.m*d.m) ≤ k*(dim*(dim-d.a)) at hw
  have hw' : (m:ℝ) + k*↑(cross (gap weights d.v) d.b+d.m*d.m:ℕ) ≤
      k*((dim*(dim-d.a):ℕ):ℝ) := by exact_mod_cast hw
  have he := scan_le _ f g (fun _ => rfl)
    (fun _ hp => atom_bound h hd t hp) (Mesh.covered hz).2
  rw [Cut.budget_eq hd]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*dim*unit by norm_num [dim,unit])
  apply le_trans he
  have h' : (m:ℝ) ≤ k*(((dim*(dim-d.a):ℕ):ℝ)-↑(cross (gap weights d.v) d.b+d.m*d.m:ℕ)) := by
    linarith only [hw']
  refine h'.trans_eq ?_
  norm_num [k,dim,unit]
  ring

#print axioms checked_row
end
end N18.Triple

