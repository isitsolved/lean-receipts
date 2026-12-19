import D1Shape104
import C4Plane104

/-! Local approximation on genuine near-diameter spokes. -/
namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset
noncomputable section
variable {K : Type} [Field K] {v : LocalOrder K} {p t : ℝ} {a z : Jet K} {d e : ℕ}

def dist4 (z a : Jet K) := (z.1.1-a.1.1)*(z.1.2-a.1.2)-4
def dot4 (z a : Jet K) := (z.2.1-a.2.1)*(z.1.2-a.1.2)+(z.1.1-a.1.1)*(z.2.2-a.2.2)
def near (v : LocalOrder K) (t : ℝ) (z a : Jet K) :=
  v.filter.high t (dist4 z a) ∧ v.filter.high t (dot4 z a)

theorem pay.weaken {g : ℝ} (a0 : pay v g a) (le : g ≤ p) : pay v p a :=
  ⟨v.filter.down (neg_le_neg le) a0.1,v.filter.down (neg_le_neg le) a0.2.1,
    v.filter.down (neg_le_neg le) a0.2.2.1,v.filter.down (neg_le_neg le) a0.2.2.2⟩

theorem premium (he : e ≤ d) (hp : 0 ≤ p) (a0 : pay v p a) (j : Label d e) :
    v.filter.high (-(4*d:ℝ)*p) (mono4 a j) := by
  apply v.filter.down _ (v.filter.mul (v.filter.mul (v.filter.mul
    (v.filter.power a0.1 j.1.1) (v.filter.power a0.2.1 j.1.2))
      (v.filter.power a0.2.2.1 j.2.1)) (v.filter.power a0.2.2.2 j.2.2))
  have sum : (j.1.1.val:ℝ) + j.1.2.val + j.2.1.val + j.2.2.val ≤ 4*d := by
    exact_mod_cast (show j.1.1.val + j.1.2.val + j.2.1.val + j.2.2.val ≤ 4*d by omega)
  linarith only [mul_le_mul_of_nonneg_right sum hp]

theorem unit_gap [CharZero K] {x y : K} (h4 : v.ord 4=0) (ht : 0<t)
    (near : v.filter.high t (x*y-4)) (low : v.filter.high (-p) y) :
    x ≠ 0 ∧ v.filter.high (-p) x⁻¹ := by
  have m : v.filter.high 0 (x*y) := by
    have fq : v.filter.high 0 4 := .inr (by rw [h4]; simp)
    simpa using v.filter.add (v.filter.down ht.le near) fq
  have above (s : ℝ) (pos : 0<s) (a : v.filter.high s (x*y)) : False := by
    have b := sub_high (v.filter.down (min_le_left s t) a) (v.filter.down (min_le_right s t) near)
    rw [sub_sub_cancel] at b
    have e : min s t ≤ (v.ord 4:ℝ) := Or.resolve_left b (by norm_num)
    rw [h4,Int.cast_zero] at e
    exact (lt_min pos ht).not_ge e
  have nz : x*y ≠ 0 := fun h => above t ht (Or.inl h)
  have eq : (v.ord (x*y):ℝ) = 0 := le_antisymm
    (le_of_not_gt (fun h => above _ h (.inr le_rfl))) (Or.resolve_left m nz)
  have hx := left_ne_zero_of_mul nz
  have hy := right_ne_zero_of_mul nz
  rw [v.mul hx hy,Int.cast_add] at eq
  refine ⟨hx,.inr ?_⟩
  rw [v.inv hx,Int.cast_neg]
  linarith only [eq,show -p ≤ (v.ord y:ℝ) from Or.resolve_left low hy]

theorem powerNear {x y : K} {q : ℝ} (h : approx v.filter t q x y) (n : ℕ) :
    approx v.filter t (n*q) (x^n) (y^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨v.filter.one,v.filter.one,by rw [sub_self]; exact v.filter.zero _⟩
  | succ n ih =>
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,pow_succ] using ih.mul h

theorem sheet [CharZero K] (h4 : v.ord 4=0) (hp : 0≤p) (ht : 0<t)
    (z0 : pay v p z) (a0 : pay v p a) (h : near v t z a) (he : e ≤ d)
    (j : Label d e) :
    v.filter.high (t-12*d*p) (mono4 z j - mono4 (psi a (z.1.1-a.1.1) z.2.1) j) := by
  let x := z.1.1-a.1.1
  obtain ⟨ne,ix⟩ := unit_gap h4 ht h.1 (sub_high z0.2.1 a0.2.1)
  have self (y : K) (f : v.filter.high (-p) y) : approx v.filter t (-(3*p)) y y :=
    ⟨v.filter.down (by linarith) f,v.filter.down (by linarith) f,
      by rw [sub_self]; exact v.filter.zero _⟩
  have join (y b : K) (f : v.filter.high (-p) y) (g : v.filter.high (t-3*p) (y-b)) :
      approx v.filter t (-(3*p)) y b := by
    have u := v.filter.down (show -(3*p) ≤ -p by linarith) f
    refine ⟨u,?_,g⟩
    have r := sub_high u (v.filter.down (show -(3*p) ≤ t-3*p by linarith) g)
    rwa [sub_sub_cancel] at r
  have h₁ : approx v.filter t (-(3*p)) z.1.1 (a.1.1+x) := by
    rw [show a.1.1+x=z.1.1 by dsimp [x];ring]
    exact self _ z0.1
  have h₂ : approx v.filter t (-(3*p)) z.1.2 (a.1.2+4/x) := by
    apply join _ _ z0.2.1
    rw [show z.1.2-(a.1.2+4/x) = dist4 z a * x⁻¹ by
      unfold dist4; change z.1.2-(a.1.2+4/x)=(x*(z.1.2-a.1.2)-4)*x⁻¹
      have n : x ≠ 0 := ne
      field_simp;ring]
    exact v.filter.down (by linarith) (v.filter.mul h.1 ix)
  have h₃ := self _ z0.2.2.1
  have h₄ : approx v.filter t (-(3*p)) z.2.2 (a.2.2-4*(z.2.1-a.2.1)/x^2) := by
    apply join _ _ z0.2.2.2
    rw [show z.2.2-(a.2.2-4*(z.2.1-a.2.1)/x^2) = dot4 z a*x⁻¹ -
        (z.2.1-a.2.1)*dist4 z a*x⁻¹^2 by
      have n : x ≠ 0 := ne
      unfold dot4 dist4
      change _ = ((z.2.1-a.2.1)*(z.1.2-a.1.2)+x*(z.2.2-a.2.2))*x⁻¹ -
        (z.2.1-a.2.1)*(x*(z.1.2-a.1.2)-4)*x⁻¹^2
      field_simp;ring]
    exact sub_high (v.filter.down (by linarith) (v.filter.mul h.2 ix))
      (v.filter.down (by norm_num;linarith)
        (v.filter.mul (v.filter.mul (sub_high z0.2.2.1 a0.2.2.1) h.1) (v.filter.power ix 2)))
  have k := (((powerNear h₁ j.1.1).mul (powerNear h₂ j.1.2)).mul
    (powerNear h₃ j.2.1)).mul (powerNear h₄ j.2.2)
  apply v.filter.down _ k.2.2
  have l : (j.1.1.val:ℝ) + j.1.2.val + j.2.1.val + j.2.2.val ≤ 4*d := by
    exact_mod_cast (show j.1.1.val + j.1.2.val + j.2.1.val + j.2.2.val ≤ 4*d by omega)
  linarith only [mul_le_mul_of_nonneg_right l hp]

end
end Erdos104D1
#print axioms Erdos104D1.sheet
