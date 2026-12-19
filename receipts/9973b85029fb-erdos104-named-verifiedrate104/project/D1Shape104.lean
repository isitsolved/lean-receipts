import D1Plot104

/-! Actual D1 display and normalized anchor graph. Every coefficient of the
restriction of every monomial has pole order at most four times its box size
times the worst pole of the anchor. -/
namespace Erdos104D1
open Finset Erdos104.OrderDet
noncomputable section
abbrev Jet (K : Type*) := (K × K) × (K × K)
abbrev Label (d e : ℕ) := (Fin d × Fin d) × (Fin d × Fin e)

variable {K P : Type*} [Field K] {v : P → LocalOrder K}
  {d e : ℕ} {a : Jet K} {g : P → ℝ}

def pay (v : LocalOrder K) (p : ℝ) (a : Jet K) :=
  v.filter.high (-p) a.1.1 ∧ v.filter.high (-p) a.1.2 ∧
  v.filter.high (-p) a.2.1 ∧ v.filter.high (-p) a.2.2

def mono4 (a : Jet K) (j : Label d e) :=
  a.1.1 ^ j.1.1.val * a.1.2 ^ j.1.2.val * a.2.1 ^ j.2.1.val * a.2.2 ^ j.2.2.val

def psi (a : Jet K) (x y : K) : Jet K :=
  ((a.1.1+x,a.1.2+4/x),(y,a.2.2-4*(y-a.2.1)/x^2))

def lift4 (a : Jet K) (j : Label d e) (x y : K) :=
  x^(3*d) * mono4 (psi a x y) j

theorem clearLift (he : e ≤ d) (a : Jet K) (j : Label d e) (x y : K) :
    lift4 a j x y =
      (a.1.1+x)^j.1.1.val * (a.1.2*x+4)^j.1.2.val * y^j.2.1.val *
      (a.2.2*x^2-4*(y-a.2.1))^j.2.2.val * x^(3*d-j.1.2.val-2*j.2.2.val) := by
  have u := j.1.2.isLt
  have w := j.2.2.isLt
  by_cases z : x=0
  · subst x
    rw [lift4,zero_pow (by omega : 3*d ≠ 0),
      zero_pow (by omega : 3*d-j.1.2.val-2*j.2.2.val ≠ 0),zero_mul,mul_zero]
  have b : a.1.2*x+4 = (a.1.2+4/x)*x := by field_simp
  have f : a.2.2*x^2-4*(y-a.2.1) = (a.2.2-4*(y-a.2.1)/x^2)*x^2 := by field_simp
  rw [b,f,mul_pow,mul_pow,←pow_mul]
  have z3 : x^(3*d) = x^j.1.2.val * x^(2*j.2.2.val) * x^(3*d-j.1.2.val-2*j.2.2.val) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  simp only [lift4,mono4,psi,z3]
  ring

theorem four (v : Filtration K) : v.high 0 4 := by
  rw [show (4:K) = 1+1+(1+1) by ring]
  exact v.add (v.add v.one v.one) (v.add v.one v.one)

theorem restrict_one (he : e ≤ d) (hg : ∀ z, 0 ≤ g z) (ha : ∀ z, pay (v z) (g z) a)
    (j : Label d e) :
    Plot v (8*d) (fun z => 4*d*g z) (lift4 a j) := by
  have aa : Plot v 1 g (fun x _ => a.1.1+x) :=
    (Plot.const _ fun z => (ha z).1).add ((Plot.X v).mono le_rfl hg)
  have bb : Plot v 1 g (fun x _ => a.1.2*x+4) := by
    have b := (Plot.const (b:=0) (g:=g) (v:=v) a.1.2 fun z => (ha z).2.1).mul (Plot.X v)
    exact (b.mono (by decide) (fun _ => by simp)).add
      ((Plot.scalar (b:=1) _ fun z => four (v z).filter).mono le_rfl hg)
  have vv : Plot v 2 g (fun x y => a.2.2*x^2-4*(y-a.2.1)) := by
    have t := ((Plot.U v).mono le_rfl hg).sub (Plot.const a.2.1 (fun z => (ha z).2.2.1))
    have f := (Plot.scalar (b:=0) _ (fun z => four (v z).filter)).mul t
    have c := (Plot.const (b:=0) (g:=g) (v:=v) a.2.2 fun z => (ha z).2.2.2).mul
      ((Plot.X v).pow 2)
    exact (c.mono (by decide) (fun _ => by simp)).sub (f.mono (by decide) (fun _ => by simp))
  have p := ((((aa.pow j.1.1.val).mul (bb.pow j.1.2.val)).mul ((Plot.U v).pow j.2.1.val)).mul
    (vv.pow j.2.2.val)).mul ((Plot.X v).pow (3*d-j.1.2.val-2*j.2.2.val))
  have eq : lift4 a j = _ := funext fun x => funext fun y => clearLift he a j x y
  rw [eq]
  apply p.mono
  · have := j.1.1.isLt
    have := j.1.2.isLt
    have := j.2.1.isLt
    have := j.2.2.isLt
    omega
  intro z
  simp only [mul_zero,add_zero]
  have h₁ : (j.1.1.val:ℝ) ≤ d := by exact_mod_cast j.1.1.isLt.le
  have h₂ : (j.1.2.val:ℝ) ≤ d := by exact_mod_cast j.1.2.isLt.le
  have h₄ : (j.2.2.val:ℝ) ≤ d := by exact_mod_cast j.2.2.isLt.le.trans he
  have u := mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₁ h₂) h₄) (hg z)
  linarith only [u,show 0 ≤ (d:ℝ)*g z from mul_nonneg (by positivity) (hg z)]

def law (c : Label d e → K) (a : Jet K) := ∑ j, c j * mono4 a j

theorem restrict_many (he : e ≤ d) (hg : ∀ z, 0 ≤ g z) (ha : ∀ z, pay (v z) (g z) a)
    {c : Label d e → K} {r : P → ℝ} (hc : ∀ z j, (v z).filter.high (-(r z)) (c j)) :
    Plot v (8*d) (fun z => r z+4*d*g z)
      (fun x y => x^(3*d) * law c (psi a x y)) := by
  have p : Plot v (8*d) (fun z => r z+4*d*g z)
      (fun x y => ∑ j, c j * lift4 a j x y) := by
    apply Plot.sum
    intro j _
    exact ((Plot.const (b:=0) (v:=v) (g:=r) (c j) fun z => hc z j).mul
      (restrict_one he hg ha j)).mono (by omega) (fun _ => le_rfl)
  convert p using 1
  funext x y
  simp only [law,lift4,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
end
end Erdos104D1
#print axioms Erdos104D1.restrict_many
