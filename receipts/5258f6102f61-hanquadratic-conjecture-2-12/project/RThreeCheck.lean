import RLargeRec

/-! A small tensor-product Bernstein certificate. The registration of each
integer inequality below is checked by kernel reduction. -/
namespace BinaryHan.Three
noncomputable section

def grid (i : ℤ) : ℝ := (i:ℝ)/20000
def Interval (l h : ℤ) (x : ℝ) : Prop := grid (2*l) ≤ x ∧ x ≤ grid (2*h)

def Quadratic (f : ℝ → ℝ) : Prop :=
  ∀ l h x : ℝ, (h-l)^2*f x = (h-x)^2*f l+(x-l)^2*f h+
    (x-l)*(h-x)*(4*f ((l+h)/2)-f l-f h)

private theorem qmix {f g k : ℝ → ℝ} (a : Quadratic f) (b : Quadratic g)
    (c : Quadratic k) : Quadratic (fun x => 4*f x-g x-k x) := by
  intro l h x
  rw [mul_sub,mul_sub,← mul_assoc,mul_comm ((h-l)^2) 4,mul_assoc,a,b,c]
  ring

private theorem onInterval {l h : ℤ} {x : ℝ} {f : ℝ → ℝ} (hx : Interval l h x)
    (hf : Quadratic f) (ha : 0 ≤ f (grid (2*l))) (hb : 0 ≤ f (grid (2*h)))
    (hc : 0 ≤ 4*f (grid (l+h))-f (grid (2*l))-f (grid (2*h))) :
    0 ≤ f x := by
  obtain ⟨hl,hh⟩ := hx
  rcases lt_or_eq_of_le (le_trans hl hh) with ht|he
  · have hm : grid (l+h) = (grid (2*l)+grid (2*h))/2 := by
      unfold grid
      push_cast
      ring
    rw [hm] at hc
    apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr ht) 2)
    rw [hf]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) ha) (mul_nonneg (sq_nonneg _) hb))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)) hc)
  · rw [show x=grid (2*l) by linarith]
    exact ha

def check1 (l h : ℤ) (g : ℤ → ℤ) : Bool :=
  decide (0 ≤ g (2*l)) && decide (0 ≤ g (2*h)) &&
    decide (0 ≤ 4*g (l+h)-g (2*l)-g (2*h))

def check2 (l h a b : ℤ) (g : ℤ → ℤ → ℤ) : Bool :=
  check1 a b (g (2*l)) && check1 a b (g (2*h)) &&
    check1 a b (fun j => 4*g (l+h) j-g (2*l) j-g (2*h) j)

def check3 (l h a b u v : ℤ) (g : ℤ → ℤ → ℤ → ℤ) : Bool :=
  check2 a b u v (g (2*l)) && check2 a b u v (g (2*h)) &&
    check2 a b u v (fun j k => 4*g (l+h) j k-g (2*l) j k-g (2*h) j k)

private theorem step1 {l h : ℤ} {x : ℝ} {f : ℝ → ℝ} {g : ℤ → ℤ}
    (hx : Interval l h x) (hf : Quadratic f)
    (he : ∀ i, 8000000000000000*f (grid i) = (g i:ℝ))
    (hg : check1 l h g = true) : 0 ≤ f x := by
  simp only [check1,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨a,b⟩,c⟩ := hg
  have a' : 0 ≤ (g (2*l):ℝ) := by exact_mod_cast a
  have b' : 0 ≤ (g (2*h):ℝ) := by exact_mod_cast b
  have c' : 0 ≤ (4:ℝ)*g (l+h)-g (2*l)-g (2*h) := by exact_mod_cast c
  apply onInterval hx hf
  · linarith only [he (2*l),a']
  · linarith only [he (2*h),b']
  · linarith only [he (l+h),he (2*l),he (2*h),c']

private theorem step2 {l h a b : ℤ} {x y : ℝ}
    {f : ℝ → ℝ → ℝ} {g : ℤ → ℤ → ℤ}
    (hx : Interval l h x) (hy : Interval a b y)
    (hxq : ∀ j, Quadratic (fun i => f i j)) (hyq : ∀ i, Quadratic (f i))
    (he : ∀ i j, 8000000000000000*f (grid i) (grid j) = (g i j:ℝ))
    (hg : check2 l h a b g = true) : 0 ≤ f x y := by
  simp only [check2,Bool.and_eq_true] at hg
  apply onInterval hx (hxq y)
  · exact step1 hy (hyq _) (he _) hg.1.1
  · exact step1 hy (hyq _) (he _) hg.1.2
  · refine step1 (f:=fun j => 4*f (grid (l+h)) j-f (grid (2*l)) j-f (grid (2*h)) j)
      hy (qmix (hyq _) (hyq _) (hyq _)) ?_ hg.2
    intro j
    push_cast
    linarith only [he (l+h) j,he (2*l) j,he (2*h) j]

theorem step3 {l h a b u v : ℤ} {x y z : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {g : ℤ → ℤ → ℤ → ℤ}
    (hx : Interval l h x) (hy : Interval a b y) (hz : Interval u v z)
    (hxq : ∀ j k, Quadratic (fun i => f i j k))
    (hyq : ∀ i k, Quadratic (fun j => f i j k))
    (hzq : ∀ i j, Quadratic (f i j))
    (he : ∀ i j k, 8000000000000000*f (grid i) (grid j) (grid k) = (g i j k:ℝ))
    (hg : check3 l h a b u v g = true) : 0 ≤ f x y z := by
  simp only [check3,Bool.and_eq_true] at hg
  apply onInterval hx (hxq y z)
  · exact step2 hy hz (hyq _) (hzq _) (he _) hg.1.1
  · exact step2 hy hz (hyq _) (hzq _) (he _) hg.1.2
  · refine step2 (f:=fun j k => 4*f (grid (l+h)) j k-f (grid (2*l)) j k-f (grid (2*h)) j k)
      hy hz (fun k => qmix (hyq _ k) (hyq _ k) (hyq _ k))
      (fun j => qmix (hzq _ j) (hzq _ j) (hzq _ j)) ?_ hg.2
    intro j k
    push_cast
    linarith only [he (l+h) j k,he (2*l) j k,he (2*h) j k]

end
end BinaryHan.Three
