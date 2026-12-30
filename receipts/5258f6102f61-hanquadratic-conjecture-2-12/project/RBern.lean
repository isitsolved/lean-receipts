import RPolyDefs
import Mathlib.Tactic.Positivity

/-! Homogeneous polynomials on a line segment. The binomial coefficients
are absorbed into the integer coordinates. Only the degrees used below
are needed. Every arithmetic operation has its evaluation lemma. -/
namespace BinaryHan.Two.Cert

structure Weights where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  sum : a + b = 1

structure C1 where
  c0 : ℤ
  c1 : ℤ

namespace C1
noncomputable def atW (p : C1) (w : Weights) : ℝ :=
  (p.c0 : ℝ) * w.a +
  (p.c1 : ℝ) * w.b

def check (p : C1) : Bool :=
  decide (0 < p.c0) && decide (0 < p.c1)
theorem pos {p : C1} (h : p.check = true) (w : Weights) : 0 < p.atW w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have ha := w.ha
  have hb := w.hb
  have q : 0 < w.a ∨ 0 < w.b := by
    by_contra! h
    linarith [w.sum]
  unfold atW
  rcases q with q|q <;> positivity

def plus (p q : C1) : C1 :=
  ⟨p.c0 + q.c0,
   p.c1 + q.c1⟩
theorem eval_plus (p q : C1) (w : Weights) :
    (p.plus q).atW w = p.atW w + q.atW w := by
  simp only [atW, plus]
  push_cast
  ring

def minus (p q : C1) : C1 :=
  ⟨p.c0 - q.c0,
   p.c1 - q.c1⟩
theorem eval_minus (p q : C1) (w : Weights) :
    (p.minus q).atW w = p.atW w - q.atW w := by
  simp only [atW, minus]
  push_cast
  ring

def sm (p : C1) (k : ℤ) : C1 :=
  ⟨p.c0 * k,
   p.c1 * k⟩
theorem eval_sm (p : C1) (k : ℤ) (w : Weights) :
    (p.sm k).atW w = p.atW w * (k : ℝ) := by
  simp only [atW, sm]
  push_cast
  ring

end C1

structure C2 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ

namespace C2
noncomputable def atW (p : C2) (w : Weights) : ℝ :=
  (p.c0 : ℝ) * w.a^2 +
  (p.c1 : ℝ) * w.a * w.b +
  (p.c2 : ℝ) * w.b^2

def check (p : C2) : Bool :=
  decide (0 < p.c0) && decide (0 < p.c1) && decide (0 < p.c2)
theorem pos {p : C2} (h : p.check = true) (w : Weights) : 0 < p.atW w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h0, h1, h2⟩ := h
  have ha := w.ha
  have hb := w.hb
  have q : 0 < w.a ∨ 0 < w.b := by
    by_contra! h
    linarith [w.sum]
  unfold atW
  rcases q with q|q <;> positivity

def plus (p q : C2) : C2 :=
  ⟨p.c0 + q.c0,
   p.c1 + q.c1,
   p.c2 + q.c2⟩
theorem eval_plus (p q : C2) (w : Weights) :
    (p.plus q).atW w = p.atW w + q.atW w := by
  simp only [atW, plus]
  push_cast
  ring

def minus (p q : C2) : C2 :=
  ⟨p.c0 - q.c0,
   p.c1 - q.c1,
   p.c2 - q.c2⟩
theorem eval_minus (p q : C2) (w : Weights) :
    (p.minus q).atW w = p.atW w - q.atW w := by
  simp only [atW, minus]
  push_cast
  ring

def sm (p : C2) (k : ℤ) : C2 :=
  ⟨p.c0 * k,
   p.c1 * k,
   p.c2 * k⟩
theorem eval_sm (p : C2) (k : ℤ) (w : Weights) :
    (p.sm k).atW w = p.atW w * (k : ℝ) := by
  simp only [atW, sm]
  push_cast
  ring

def mul (p : C1) (q : C1) : C2 :=
  ⟨p.c0 * q.c0,
   p.c0 * q.c1 + p.c1 * q.c0,
   p.c1 * q.c1⟩
theorem eval_mul (p : C1) (q : C1) (w : Weights) :
    (mul p q).atW w = p.atW w * q.atW w := by
  simp only [mul, atW, C1.atW, C1.atW]
  push_cast
  ring

end C2

structure C3 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ

namespace C3
noncomputable def atW (p : C3) (w : Weights) : ℝ :=
  (p.c0 : ℝ) * w.a^3 +
  (p.c1 : ℝ) * w.a^2 * w.b +
  (p.c2 : ℝ) * w.a * w.b^2 +
  (p.c3 : ℝ) * w.b^3

def check (p : C3) : Bool :=
  decide (0 < p.c0) && decide (0 < p.c1) && decide (0 < p.c2) && decide (0 < p.c3)
theorem pos {p : C3} (h : p.check = true) (w : Weights) : 0 < p.atW w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have ha := w.ha
  have hb := w.hb
  have q : 0 < w.a ∨ 0 < w.b := by
    by_contra! h
    linarith [w.sum]
  unfold atW
  rcases q with q|q <;> positivity

def plus (p q : C3) : C3 :=
  ⟨p.c0 + q.c0,
   p.c1 + q.c1,
   p.c2 + q.c2,
   p.c3 + q.c3⟩
theorem eval_plus (p q : C3) (w : Weights) :
    (p.plus q).atW w = p.atW w + q.atW w := by
  simp only [atW, plus]
  push_cast
  ring

def minus (p q : C3) : C3 :=
  ⟨p.c0 - q.c0,
   p.c1 - q.c1,
   p.c2 - q.c2,
   p.c3 - q.c3⟩
theorem eval_minus (p q : C3) (w : Weights) :
    (p.minus q).atW w = p.atW w - q.atW w := by
  simp only [atW, minus]
  push_cast
  ring

def sm (p : C3) (k : ℤ) : C3 :=
  ⟨p.c0 * k,
   p.c1 * k,
   p.c2 * k,
   p.c3 * k⟩
theorem eval_sm (p : C3) (k : ℤ) (w : Weights) :
    (p.sm k).atW w = p.atW w * (k : ℝ) := by
  simp only [atW, sm]
  push_cast
  ring

def mul (p : C1) (q : C2) : C3 :=
  ⟨p.c0 * q.c0,
   p.c0 * q.c1 + p.c1 * q.c0,
   p.c0 * q.c2 + p.c1 * q.c1,
   p.c1 * q.c2⟩
theorem eval_mul (p : C1) (q : C2) (w : Weights) :
    (mul p q).atW w = p.atW w * q.atW w := by
  simp only [mul, atW, C1.atW, C2.atW]
  push_cast
  ring

end C3

structure C4 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ

namespace C4
noncomputable def atW (p : C4) (w : Weights) : ℝ :=
  (p.c0 : ℝ) * w.a^4 +
  (p.c1 : ℝ) * w.a^3 * w.b +
  (p.c2 : ℝ) * w.a^2 * w.b^2 +
  (p.c3 : ℝ) * w.a * w.b^3 +
  (p.c4 : ℝ) * w.b^4

def check (p : C4) : Bool :=
  decide (0 < p.c0) && decide (0 < p.c1) && decide (0 < p.c2) && decide (0 < p.c3) && decide (0 < p.c4)
theorem pos {p : C4} (h : p.check = true) (w : Weights) : 0 < p.atW w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have ha := w.ha
  have hb := w.hb
  have q : 0 < w.a ∨ 0 < w.b := by
    by_contra! h
    linarith [w.sum]
  unfold atW
  rcases q with q|q <;> positivity

def plus (p q : C4) : C4 :=
  ⟨p.c0 + q.c0,
   p.c1 + q.c1,
   p.c2 + q.c2,
   p.c3 + q.c3,
   p.c4 + q.c4⟩
theorem eval_plus (p q : C4) (w : Weights) :
    (p.plus q).atW w = p.atW w + q.atW w := by
  simp only [atW, plus]
  push_cast
  ring

def minus (p q : C4) : C4 :=
  ⟨p.c0 - q.c0,
   p.c1 - q.c1,
   p.c2 - q.c2,
   p.c3 - q.c3,
   p.c4 - q.c4⟩
theorem eval_minus (p q : C4) (w : Weights) :
    (p.minus q).atW w = p.atW w - q.atW w := by
  simp only [atW, minus]
  push_cast
  ring

def sm (p : C4) (k : ℤ) : C4 :=
  ⟨p.c0 * k,
   p.c1 * k,
   p.c2 * k,
   p.c3 * k,
   p.c4 * k⟩
theorem eval_sm (p : C4) (k : ℤ) (w : Weights) :
    (p.sm k).atW w = p.atW w * (k : ℝ) := by
  simp only [atW, sm]
  push_cast
  ring

def mul (p : C2) (q : C2) : C4 :=
  ⟨p.c0 * q.c0,
   p.c0 * q.c1 + p.c1 * q.c0,
   p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0,
   p.c1 * q.c2 + p.c2 * q.c1,
   p.c2 * q.c2⟩
theorem eval_mul (p : C2) (q : C2) (w : Weights) :
    (mul p q).atW w = p.atW w * q.atW w := by
  simp only [mul, atW, C2.atW, C2.atW]
  push_cast
  ring

end C4

structure C8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ

namespace C8
noncomputable def atW (p : C8) (w : Weights) : ℝ :=
  (p.c0 : ℝ) * w.a^8 +
  (p.c1 : ℝ) * w.a^7 * w.b +
  (p.c2 : ℝ) * w.a^6 * w.b^2 +
  (p.c3 : ℝ) * w.a^5 * w.b^3 +
  (p.c4 : ℝ) * w.a^4 * w.b^4 +
  (p.c5 : ℝ) * w.a^3 * w.b^5 +
  (p.c6 : ℝ) * w.a^2 * w.b^6 +
  (p.c7 : ℝ) * w.a * w.b^7 +
  (p.c8 : ℝ) * w.b^8

def check (p : C8) : Bool :=
  decide (0 < p.c0) && decide (0 < p.c1) && decide (0 < p.c2) && decide (0 < p.c3) && decide (0 < p.c4) && decide (0 < p.c5) && decide (0 < p.c6) && decide (0 < p.c7) && decide (0 < p.c8)
theorem pos {p : C8} (h : p.check = true) (w : Weights) : 0 < p.atW w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have ha := w.ha
  have hb := w.hb
  have q : 0 < w.a ∨ 0 < w.b := by
    by_contra! h
    linarith [w.sum]
  unfold atW
  rcases q with q|q <;> positivity

def plus (p q : C8) : C8 :=
  ⟨p.c0 + q.c0,
   p.c1 + q.c1,
   p.c2 + q.c2,
   p.c3 + q.c3,
   p.c4 + q.c4,
   p.c5 + q.c5,
   p.c6 + q.c6,
   p.c7 + q.c7,
   p.c8 + q.c8⟩
theorem eval_plus (p q : C8) (w : Weights) :
    (p.plus q).atW w = p.atW w + q.atW w := by
  simp only [atW, plus]
  push_cast
  ring

def minus (p q : C8) : C8 :=
  ⟨p.c0 - q.c0,
   p.c1 - q.c1,
   p.c2 - q.c2,
   p.c3 - q.c3,
   p.c4 - q.c4,
   p.c5 - q.c5,
   p.c6 - q.c6,
   p.c7 - q.c7,
   p.c8 - q.c8⟩
theorem eval_minus (p q : C8) (w : Weights) :
    (p.minus q).atW w = p.atW w - q.atW w := by
  simp only [atW, minus]
  push_cast
  ring

def sm (p : C8) (k : ℤ) : C8 :=
  ⟨p.c0 * k,
   p.c1 * k,
   p.c2 * k,
   p.c3 * k,
   p.c4 * k,
   p.c5 * k,
   p.c6 * k,
   p.c7 * k,
   p.c8 * k⟩
theorem eval_sm (p : C8) (k : ℤ) (w : Weights) :
    (p.sm k).atW w = p.atW w * (k : ℝ) := by
  simp only [atW, sm]
  push_cast
  ring

def mul (p : C4) (q : C4) : C8 :=
  ⟨p.c0 * q.c0,
   p.c0 * q.c1 + p.c1 * q.c0,
   p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0,
   p.c0 * q.c3 + p.c1 * q.c2 + p.c2 * q.c1 + p.c3 * q.c0,
   p.c0 * q.c4 + p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1 + p.c4 * q.c0,
   p.c1 * q.c4 + p.c2 * q.c3 + p.c3 * q.c2 + p.c4 * q.c1,
   p.c2 * q.c4 + p.c3 * q.c3 + p.c4 * q.c2,
   p.c3 * q.c4 + p.c4 * q.c3,
   p.c4 * q.c4⟩
theorem eval_mul (p : C4) (q : C4) (w : Weights) :
    (mul p q).atW w = p.atW w * q.atW w := by
  simp only [mul, atW, C4.atW, C4.atW]
  push_cast
  ring

end C8

end BinaryHan.Two.Cert
