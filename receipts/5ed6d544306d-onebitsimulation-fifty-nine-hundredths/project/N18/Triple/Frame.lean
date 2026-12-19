import N18.Triple.Scan
import N18.Triple.Bias
import N18.Triple.Sweep

/-! # An entire rectangle in the bias and tilt coordinates -/
namespace N18.Triple
open Quadrature Radial
noncomputable section
set_option maxHeartbeats 900000

def Frame.validInputs (k : Frame) : Bool :=
  decide (k.a ≤ dim) && (corners k.a).all (fun v => decide
    (v.1+v.2.1+v.2.2=k.a ∧ v.1 ≤ weights.1 ∧ v.2.1 ≤ weights.2.1 ∧ v.2.2 ≤ weights.2.2))

structure Ready (q : Band) (k : Frame) : Prop where
  mesh : k.z.Valid
  angles : Nonempty (Certified k.r)
  tilt : arc q.first q.last k.axes = true
  inputs : k.validInputs = true
  lower : Tested law k q.lo k.left
  upper : Tested law k q.hi k.right

def Frame.slope (k : Frame) (a b : ℝ) := a • scaled k.left + b • scaled k.right

variable {q : Band} {k : Frame} {p a b : ℝ} {u : Direction}

theorem end_bound (h : Ready q k) (g : Certified k.r) (hh : InTilt q u)
    {e : Edge} {f : Vec} (hc : 180000000 ≤ e.c) (ht : Tested law k e f)
    (o : Order) {y : ℝ} (hy : 0 ≤ y) (he : u.z^2+y^2=1) :
    estimate k.z g.grid (val e.c) (corner o (val k.a)) (scaled f) (val e.s) |u.z| y ≤
      2*k.r.n*(budget (corner o (val k.a)) (scaled f) - val k.m^2) := by
  rw [← token_eq]
  refine arc_bound (under_estimate h.mesh _ _ _ _ (val_pos _)) h.tilt ?_
    (by rw [sq_abs,he]) hy hh.1 hh.2
  intro t hmem
  have hm := token_mem o k.a
  have hI := h.inputs
  simp only [Frame.validInputs,Bool.and_eq_true,decide_eq_true_eq] at hI
  have hD : Cut.Valid ⟨k.a,f,k.m,e.c,e.s,token o k.a⟩ :=
    ⟨hc,hI.1,of_decide_eq_true (List.all_eq_true.mp hI.2 _ hm)⟩
  exact checked_row g h.mesh hD (List.all_eq_true.mp (ht _ hm) t hmem)

theorem mix_budget {w f f' : R3} {m : ℝ}
    (ha : a+b=1) (n : ℕ) :
    a*(2*n*(budget w f-m^2))+b*(2*n*(budget w f'-m^2)) =
      2*n*(budget w (a • f+b • f')-m^2) := by
  simp only [budget,add_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination (2*n*(1-mass w-m^2))*ha

theorem ready_pass (h : Ready q k) (hv : q.check = true) (hm : Mix q p a b)
    (hh : InTilt q u) : Pass p u (val k.a) (k.slope a b) (val k.m) := by
  intro o
  let y := Real.sqrt (1-u.z^2)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have he : u.z^2+y^2=1 := by
    rw [show y^2 = 1-u.z^2 from Real.sq_sqrt (by nlinarith [u.unit,sq_nonneg u.x,sq_nonneg u.y])]
    ring
  obtain ⟨g⟩ := h.angles
  let v := corner o (val k.a)
  have x₀ := mean_upper g.grid h.mesh p u v (k.slope a b) hy he
  have x₁ : estimate k.z g.grid (bias p) v (k.slope a b) (scale p) |u.z| y ≤
      a*estimate k.z g.grid (val q.lo.c) v (scaled k.left) (val q.lo.s) |u.z| y +
      b*estimate k.z g.grid (val q.hi.c) v (scaled k.right) (val q.hi.s) |u.z| y := by
    rw [hm.bias_eq]
    exact area_mix (Mesh.covered h.mesh) (fun z _ _ h' => row_bias g.grid v _ _ _ _ _ _ _ z
      hm.left hm.right hm.sum (scale_nonneg _) hy hm.scale_le h')
  simp only [Band.check,Edge.fits,Bool.and_eq_true,decide_eq_true_eq] at hv
  have x₂ := add_le_add
    (mul_le_mul_of_nonneg_left (end_bound h g hh hv.1.2.1 h.lower o hy he) hm.left)
    (mul_le_mul_of_nonneg_left (end_bound h g hh hv.2.1 h.upper o hy he) hm.right)
  rw [mix_budget hm.sum] at x₂
  have h₃ := (x₀.trans x₁).trans x₂
  have hn : (0:ℝ) < k.r.n := by exact_mod_cast g.pos
  exact le_sub_iff_add_le.mp (le_of_mul_le_mul_left h₃ (show 0 < (2:ℝ)*k.r.n by positivity))

#print axioms ready_pass
end
end N18.Triple
