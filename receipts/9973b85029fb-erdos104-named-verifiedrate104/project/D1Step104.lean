import D1Near104
import D1Rows104

/-! The local D1 anchor ledger. -/
namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset
noncomputable section
variable {K : Type} [Field K] {v : LocalOrder K} {p t : ℝ} {a z : Jet K} {d e b : ℕ}

def scale (b d N : ℕ) : ℝ := (N:ℝ) + 32*((d:ℝ)+(b:ℝ)+1)

theorem scale_pos (b d N : ℕ) : 0 < scale b d N := by unfold scale; positivity

theorem lost [CharZero K] (h4 : v.ord 4=0) (hp : 0≤p) (ht : 0<t)
    (z0 : pay v p z) (a0 : pay v p a) (h : near v t z a)
    {c : Label b b → K} {g : ℝ} (hc : ∀ i, v.filter.high (-g) (c i)) (eq : law c z = 0) :
    v.filter.high (t-15*b*p-g)
      ((z.1.1-a.1.1)^(3*b) * law c (psi a (z.1.1-a.1.1) z.2.1)) := by
  have h₀ : v.filter.high (-g + (t-12*b*p))
      (law c z - law c (psi a (z.1.1-a.1.1) z.2.1)) := by
    rw [law,law,←sum_sub_distrib]
    apply v.filter.sum
    intro i _
    rw [←mul_sub]
    exact v.filter.mul (hc i) (sheet h4 hp ht z0 a0 h le_rfl i)
  rw [eq,zero_sub] at h₀
  have h₁ := v.filter.neg h₀
  rw [neg_neg] at h₁
  apply v.filter.down _ (v.filter.mul (v.filter.power (sub_high z0.1 a0.1) (3*b)) h₁)
  push_cast
  exact le_of_eq (by ring)

variable {J H : Finset Idx} {r : Idx → K} {N : ℕ}
    {M : Label d e → Idx → K} {c : Label b b → K}

theorem step [CharZero K] (h4 : v.ord 4=0) (hp : 0≤p) (ht : 0<t)
    (z0 : pay v p z) (a0 : pay v p a) (h : near v t z a)
    (de : e ≤ d) (A : Plan (box (8*d)) J H r N)
    (hm : ∀ i, low v (box (8*d)) (M i) (4*d*p))
    (me : ∀ i x y, plot (box (8*d)) (M i) x y = lift4 a i x y)
    {g : ℝ} (gg : 0≤g) (hr : low v H r g) (hc : ∀ i, v.filter.high (-g) (c i))
    (re : ∀ x y, plot H r x y = x^(3*b) * law c (psi a x y)) (eq : law c z = 0) :
    ∃ u, carrier (A.rows M) u ∧ ∀ j, v.filter.high
      (t-scale b d N * (p + g + (g+(v.ord A.lead:ℝ)))) (mono4 z j - u j) := by
  let x := z.1.1-a.1.1
  let y := z.2.1
  have gl : 0 ≤ g+(v.ord A.lead:ℝ) := by
    have h₀ : -g ≤ (v.ord A.lead:ℝ) := Or.resolve_left (A.price v g gg hr).1 A.nz
    linarith only [h₀]
  have hx : v.filter.high (-p) x := sub_high z0.1 a0.1
  obtain ⟨ne,inv⟩ := unit_gap h4 ht h.1 (sub_high z0.2.1 a0.2.1)
  have nx : x ≠ 0 := ne
  have loss : v.filter.high (t-15*b*p-g) (plot H r x y) := by
    rw [re]
    exact lost h4 hp ht z0 a0 h hc eq
  refine ⟨_,A.blend_span M x y (x⁻¹^(3*d)),?_⟩
  intro j
  let Z := mono4 (psi a x y) j
  have bnd := A.blend_near M v g _ gg hr hm x y p _ hp hx z0.2.2.1 loss j
  rw [me,lift4] at bnd
  have prod := v.filter.mul (v.filter.power inv (3*d)) bnd
  change v.filter.high _ (x⁻¹^(3*d)*(x^(3*d)*Z-A.blend M x y j)) at prod
  rw [mul_sub,←mul_assoc,←mul_pow,inv_mul_cancel₀ nx,one_pow,one_mul] at prod
  rw [←sub_add_sub_cancel (mono4 z j) Z]
  have lo : 0 ≤ scale b d N := (scale_pos _ _ _).le
  have o : scale b d N * p ≤ scale b d N * (p+g+(g+(v.ord A.lead:ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith only [gl,gg]) lo
  apply v.filter.add
  · apply v.filter.down _ (sheet h4 hp ht z0 a0 h de j)
    have l : 12*(d:ℝ) ≤ scale b d N := by unfold scale; linarith
    linarith only [o,mul_le_mul_of_nonneg_right l hp]
  apply v.filter.down _ prod
  have l : 3*d + 4*(d:ℝ) + 15*b + (N+1:ℝ) ≤ scale b d N := by unfold scale; linarith
  have m : (N+1:ℝ) ≤ scale b d N := by unfold scale; linarith
  have l' : (1:ℝ) ≤ scale b d N := by unfold scale; linarith
  push_cast
  linarith only [mul_le_mul_of_nonneg_right l hp,mul_le_mul_of_nonneg_right m gl,
    mul_le_mul_of_nonneg_right l' gg]

end
end Erdos104D1
#print axioms Erdos104D1.step
