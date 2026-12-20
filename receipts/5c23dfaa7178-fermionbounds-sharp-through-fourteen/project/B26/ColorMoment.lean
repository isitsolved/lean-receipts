import B26.ColorWeight

/-!
Positive coefficients in a two-color test. After complementing one input,
the test splits into the squared norms of the components in which exactly
k particles have moved to a different color.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

def shear (z : ℂ) : Mat ℂ := fun i j =>
  if i = j then 1 else if i = 2 ∧ j = 0 then z else 0

def probe (z : ℂ) : Mat ℂ :=
  rotate (pivot (mm (adj (shear 1)) (shear z)))

lemma probe_two (z : ℂ) : adj (two (adj (probe z))) = probe z := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [probe, rotate, pivot, mm, adj, two, s23, eye, shear]

lemma shear_last (z : ℂ) : mm (adj (shear 1)) (shear z) 2 2 = 1 := by
  simp [mm, adj, shear]

lemma shear_minor (z : ℂ) (a b c d e f : Bool) :
    minor (shear z) (occupancy a b c) (occupancy d e f) =
      (if d && !a then z else 1) *
        minor (shear 1) (occupancy a b c) (occupancy d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, first, second, pair, shear]

lemma shear_zero (b c e f : Bool) :
    minor (shear 1) (occupancy true b c) (occupancy false e f) = 0 := by
  cases b <;> cases c <;> cases e <;> cases f <;>
    simp [minor, occupancy, first, second, pair, shear]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma shear_block (z : ℂ) (s t : Config ι) :
    block (shear z) s t =
    z ^ (t.1.card - s.1.card) * block (shear 1) s t := by
  have move (i : ι) : minor (shear z) (site i s) (site i t) =
      (if i ∈ t.1 \ s.1 then z else 1) * minor (shear 1) (site i s) (site i t) := by
    rw [site, site, shear_minor]
    simp
  unfold block
  simp_rw [move]
  rw [prod_mul_distrib, ← prod_filter, show univ.filter (fun i => i ∈ t.1 \ s.1) = t.1 \ s.1 by ext; simp, prod_const]
  by_cases h : s.1 ⊆ t.1
  · rw [card_sdiff_of_subset h]
  obtain ⟨i, hi, hni⟩ := not_subset.mp h
  have hz : minor (shear 1) (site i s) (site i t) = 0 := by
    simp [site, hi, hni, shear_zero]
  rw [prod_eq_zero (mem_univ i) hz, mul_zero, mul_zero]

lemma shear_amp {x : State ι} {p : ℕ} (hx : Degree p x) (y u : State ι)
    (z : ℂ) (s : Config ι) :
    act (shear z) (amp x y u) s =
      z ^ (p - s.1.card) * act (shear 1) (amp x y u) s := by
  rw [act, act, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [shear_block, mul_assoc]
  by_cases h : t.1.card = p
  · rw [h]
  · simp [amp, hx _ h]


/-- Mass of the part that moved k particles out of the first copy. -/
def mass (p : ℕ) (v : Vector ι) (k : ℕ) : ℝ :=
  ∑ s : Config ι with p - s.1.card = k, Complex.normSq (v s)

omit [LinearOrder ι] in
lemma mass_nonneg (p : ℕ) (v : Vector ι) (k : ℕ) : 0 ≤ mass p v k :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma shear_dot {x : State ι} {p : ℕ} (hx : Degree p x) (y u : State ι) (z : ℂ) :
    dot (act (shear 1) (amp x y u)) (act (shear z) (amp x y u)) =
      ∑ k ∈ range (p+1), (mass p (act (shear 1) (amp x y u)) k : ℂ) * z ^ k := by
  have hr (s : Config ι) (_ : s ∈ (univ : Finset (Config ι))) :
      p - s.1.card ∈ range (p+1) := mem_range.mpr (by omega)
  unfold dot
  rw [← sum_fiberwise_of_maps_to hr]
  refine sum_congr rfl fun k _ => ?_
  rw [mass, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [shear_amp hx y u z, (mem_filter.mp hs).2, ← Complex.mul_conj]
  ring

lemma probe_orbit {x y : State ι} {p q r : ℕ} (hx : Degree p x) (hy : Degree q y)
    {w : State ι} (hw : Degree r w) (z : ℂ) :
    evaluate (probe z) (orbit x y w) =
      ∑ k ∈ range (p+1),
        (mass p (act (shear 1) (amp x w (holes y))) k : ℂ) * z ^ k := by
  rw [probe, evaluate_rotate hy hw]
  have hc : evaluate (pivot (mm (adj (shear 1)) (shear z))) (orbit x w y) =
      evaluate (mm (adj (shear 1)) (shear z)) (orbit x w (holes y)) :=
    cross_orbit _ _ (shear_last z) _ _ hy
  rw [hc, evaluate_orbit, act_mul, dot_adjoint, shear_dot hx]

lemma shear_at_zero : shear 0 = eye := by
  funext i j
  simp [shear, eye]


lemma mass_zero {x : State ι} {p : ℕ} (hx : Degree p x) (y u : State ι) :
    mass p (act (shear 1) (amp x y u)) 0 =
      Fock.sq x * Fock.sq y * Fock.sq u := by
  let v := amp x y u
  have hd : dot (act (shear 1) v) v = dot v v := by
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s.1.card = p
    · have e := shear_amp hx y u 0 s
      rw [h, Nat.sub_self, pow_zero, one_mul, shear_at_zero, act_eye] at e
      rw [show act (shear 1) v s = v s from e.symm]
    · simp [v, amp, hx _ h]
  have e := shear_dot hx y u 0
  rw [shear_at_zero, act_eye, hd, dot_tensor, innerC_self, innerC_self,
    innerC_self, sum_eq_single 0] at e
  · apply Complex.ofReal_injective
    simpa using e.symm
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- Coefficients of a two-copy mixing polynomial. -/
def Moments (p : ℕ) (P : Poly Three) (c : ℕ → ℝ) : Prop :=
  c 0 = 1 ∧ (∀ k, 0 ≤ c k) ∧
    ∀ z : ℂ, evaluate (probe z) P = ∑ k ∈ range (p+1), (c k : ℂ) * z ^ k

theorem orbit_moments {x y w : State ι} {p q r : ℕ}
    (hx : Degree p x) (hy : Degree q y) (hw : Degree r w)
    (nx : Fock.sq x = 1) (ny : Fock.sq y = 1) (nw : Fock.sq w = 1) :
    ∃ c, Moments p (orbit x y w) c := by
  refine ⟨mass p (act (shear 1) (amp x w (holes y))), ?_, mass_nonneg _ _,
    probe_orbit hx hy hw⟩
  rw [mass_zero hx, holes_sq, nx, nw, ny, one_mul, one_mul]

end
end B26.Color
