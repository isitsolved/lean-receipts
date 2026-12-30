import RSegDefs

/-! Evaluation in units of one power of the common denominator per degree. -/
namespace BinaryHan.Two.Cert

noncomputable def grid : ℝ := 4800000000000
theorem grid_pos : 0 < grid := by norm_num [grid]


namespace C1
noncomputable def val (p : C1) (w : Weights) : ℝ := p.atW w / grid^1
theorem val_pos {p : C1} (h : p.check = true) (w : Weights) : 0 < p.val w :=
  div_pos (pos h w) (pow_pos grid_pos _)
theorem val_plus (p q : C1) (w : Weights) :
    (p.plus q).val w = p.val w + q.val w := by rw [val, eval_plus, add_div, val, val]
theorem val_minus (p q : C1) (w : Weights) :
    (p.minus q).val w = p.val w - q.val w := by rw [val, eval_minus, sub_div, val, val]
theorem val_sm (p : C1) (z : ℤ) (w : Weights) :
    (p.sm z).val w = p.val w * z := by rw [val, eval_sm, val]; ring
end C1

namespace C2
noncomputable def val (p : C2) (w : Weights) : ℝ := p.atW w / grid^2
theorem val_pos {p : C2} (h : p.check = true) (w : Weights) : 0 < p.val w :=
  div_pos (pos h w) (pow_pos grid_pos _)
theorem val_plus (p q : C2) (w : Weights) :
    (p.plus q).val w = p.val w + q.val w := by rw [val, eval_plus, add_div, val, val]
theorem val_minus (p q : C2) (w : Weights) :
    (p.minus q).val w = p.val w - q.val w := by rw [val, eval_minus, sub_div, val, val]
theorem val_sm (p : C2) (z : ℤ) (w : Weights) :
    (p.sm z).val w = p.val w * z := by rw [val, eval_sm, val]; ring
theorem val_mul (p : C1) (q : C1) (w : Weights) :
    (mul p q).val w = p.val w * q.val w := by
  rw [val, eval_mul, C1.val, C1.val, div_mul_div_comm, ← pow_add]

def fit (l h : ℤ) (p d : C2) : Bool :=
  ((p.sm 100000).minus (d.sm l)).check && ((d.sm h).minus (p.sm 100000)).check

theorem fit_ok {l h : ℤ} {p d : C2} (g : fit l h p d = true) (w : Weights)
    (hd : 0 < d.val w) : Span l h (p.val w / d.val w) := by
  obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.mp g
  have h1 := val_pos g1 w
  have h2 := val_pos g2 w
  rw [val_minus, val_sm, val_sm] at h1 h2
  norm_num only [Int.cast_ofNat] at h1 h2
  unfold Span
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    linarith
end C2

namespace C3
noncomputable def val (p : C3) (w : Weights) : ℝ := p.atW w / grid^3
theorem val_pos {p : C3} (h : p.check = true) (w : Weights) : 0 < p.val w :=
  div_pos (pos h w) (pow_pos grid_pos _)
theorem val_plus (p q : C3) (w : Weights) :
    (p.plus q).val w = p.val w + q.val w := by rw [val, eval_plus, add_div, val, val]
theorem val_minus (p q : C3) (w : Weights) :
    (p.minus q).val w = p.val w - q.val w := by rw [val, eval_minus, sub_div, val, val]
theorem val_sm (p : C3) (z : ℤ) (w : Weights) :
    (p.sm z).val w = p.val w * z := by rw [val, eval_sm, val]; ring
theorem val_mul (p : C1) (q : C2) (w : Weights) :
    (mul p q).val w = p.val w * q.val w := by
  rw [val, eval_mul, C1.val, C2.val, div_mul_div_comm, ← pow_add]

def fit (l h : ℤ) (p d : C3) : Bool :=
  ((p.sm 100000).minus (d.sm l)).check && ((d.sm h).minus (p.sm 100000)).check

theorem fit_ok {l h : ℤ} {p d : C3} (g : fit l h p d = true) (w : Weights)
    (hd : 0 < d.val w) : Span l h (p.val w / d.val w) := by
  obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.mp g
  have h1 := val_pos g1 w
  have h2 := val_pos g2 w
  rw [val_minus, val_sm, val_sm] at h1 h2
  norm_num only [Int.cast_ofNat] at h1 h2
  unfold Span
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    linarith

def testA (i : Row) (s t d : C3) : Bool :=
  d.check && fit i.ul i.uh s d && fit i.yl i.yh t d && fit i.al i.ah (t.minus (s.sm 3)) d
theorem testA_ok {i : Row} {s t d : C3} (g : testA i s t d = true) (w : Weights) :
    InA i (s.val w/d.val w) (t.val w/d.val w) := by
  simp only [testA, Bool.and_eq_true, and_assoc] at g
  have hd := val_pos g.1 w
  refine ⟨fit_ok g.2.1 w hd, fit_ok g.2.2.1 w hd, ?_⟩
  have h := fit_ok g.2.2.2 w hd
  rw [val_minus, val_sm, sub_div] at h
  norm_num only [Int.cast_ofNat] at h
  rwa [← mul_div_assoc, mul_comm (3:ℝ)]
end C3

namespace C4
noncomputable def val (p : C4) (w : Weights) : ℝ := p.atW w / grid^4
theorem val_pos {p : C4} (h : p.check = true) (w : Weights) : 0 < p.val w :=
  div_pos (pos h w) (pow_pos grid_pos _)
theorem val_plus (p q : C4) (w : Weights) :
    (p.plus q).val w = p.val w + q.val w := by rw [val, eval_plus, add_div, val, val]
theorem val_minus (p q : C4) (w : Weights) :
    (p.minus q).val w = p.val w - q.val w := by rw [val, eval_minus, sub_div, val, val]
theorem val_sm (p : C4) (z : ℤ) (w : Weights) :
    (p.sm z).val w = p.val w * z := by rw [val, eval_sm, val]; ring
theorem val_mul (p : C2) (q : C2) (w : Weights) :
    (mul p q).val w = p.val w * q.val w := by
  rw [val, eval_mul, C2.val, C2.val, div_mul_div_comm, ← pow_add]

def fit (l h : ℤ) (p d : C4) : Bool :=
  ((p.sm 100000).minus (d.sm l)).check && ((d.sm h).minus (p.sm 100000)).check

theorem fit_ok {l h : ℤ} {p d : C4} (g : fit l h p d = true) (w : Weights)
    (hd : 0 < d.val w) : Span l h (p.val w / d.val w) := by
  obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.mp g
  have h1 := val_pos g1 w
  have h2 := val_pos g2 w
  rw [val_minus, val_sm, val_sm] at h1 h2
  norm_num only [Int.cast_ofNat] at h1 h2
  unfold Span
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    linarith

def testA (i : Row) (s t d : C4) : Bool :=
  d.check && fit i.ul i.uh s d && fit i.yl i.yh t d && fit i.al i.ah (t.minus (s.sm 3)) d
theorem testA_ok {i : Row} {s t d : C4} (g : testA i s t d = true) (w : Weights) :
    InA i (s.val w/d.val w) (t.val w/d.val w) := by
  simp only [testA, Bool.and_eq_true, and_assoc] at g
  have hd := val_pos g.1 w
  refine ⟨fit_ok g.2.1 w hd, fit_ok g.2.2.1 w hd, ?_⟩
  have h := fit_ok g.2.2.2 w hd
  rw [val_minus, val_sm, sub_div] at h
  norm_num only [Int.cast_ofNat] at h
  rwa [← mul_div_assoc, mul_comm (3:ℝ)]

def testB (i : Row) (s t d : C4) : Bool :=
  d.check && fit i.tl i.th s d && fit i.hl i.hh (t.plus (s.sm 6)) d &&
    fit i.zl i.zh t d && fit i.ll i.lh (t.minus (s.sm 4)) d
theorem testB_ok {i : Row} {s t d : C4} (g : testB i s t d = true) (w : Weights) :
    InB i (s.val w/d.val w) (t.val w/d.val w) := by
  simp only [testB, Bool.and_eq_true, and_assoc] at g
  have hd := val_pos g.1 w
  refine ⟨fit_ok g.2.1 w hd, ?_, fit_ok g.2.2.2.1 w hd, ?_⟩
  · have h := fit_ok g.2.2.1 w hd
    rw [val_plus, val_sm, add_div] at h
    norm_num only [Int.cast_ofNat] at h
    rwa [← mul_div_assoc, mul_comm (6:ℝ)]
  · have h := fit_ok g.2.2.2.2 w hd
    rw [val_minus, val_sm, sub_div] at h
    norm_num only [Int.cast_ofNat] at h
    rwa [← mul_div_assoc, mul_comm (4:ℝ)]
end C4

namespace C8
noncomputable def val (p : C8) (w : Weights) : ℝ := p.atW w / grid^8
theorem val_pos {p : C8} (h : p.check = true) (w : Weights) : 0 < p.val w :=
  div_pos (pos h w) (pow_pos grid_pos _)
theorem val_plus (p q : C8) (w : Weights) :
    (p.plus q).val w = p.val w + q.val w := by rw [val, eval_plus, add_div, val, val]
theorem val_minus (p q : C8) (w : Weights) :
    (p.minus q).val w = p.val w - q.val w := by rw [val, eval_minus, sub_div, val, val]
theorem val_sm (p : C8) (z : ℤ) (w : Weights) :
    (p.sm z).val w = p.val w * z := by rw [val, eval_sm, val]; ring
theorem val_mul (p : C4) (q : C4) (w : Weights) :
    (mul p q).val w = p.val w * q.val w := by
  rw [val, eval_mul, C4.val, C4.val, div_mul_div_comm, ← pow_add]

def fit (l h : ℤ) (p d : C8) : Bool :=
  ((p.sm 100000).minus (d.sm l)).check && ((d.sm h).minus (p.sm 100000)).check

theorem fit_ok {l h : ℤ} {p d : C8} (g : fit l h p d = true) (w : Weights)
    (hd : 0 < d.val w) : Span l h (p.val w / d.val w) := by
  obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.mp g
  have h1 := val_pos g1 w
  have h2 := val_pos g2 w
  rw [val_minus, val_sm, val_sm] at h1 h2
  norm_num only [Int.cast_ofNat] at h1 h2
  unfold Span
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    linarith

def testB (i : Row) (s t d : C8) : Bool :=
  d.check && fit i.tl i.th s d && fit i.hl i.hh (t.plus (s.sm 6)) d &&
    fit i.zl i.zh t d && fit i.ll i.lh (t.minus (s.sm 4)) d
theorem testB_ok {i : Row} {s t d : C8} (g : testB i s t d = true) (w : Weights) :
    InB i (s.val w/d.val w) (t.val w/d.val w) := by
  simp only [testB, Bool.and_eq_true, and_assoc] at g
  have hd := val_pos g.1 w
  refine ⟨fit_ok g.2.1 w hd, ?_, fit_ok g.2.2.2.1 w hd, ?_⟩
  · have h := fit_ok g.2.2.1 w hd
    rw [val_plus, val_sm, add_div] at h
    norm_num only [Int.cast_ofNat] at h
    rwa [← mul_div_assoc, mul_comm (6:ℝ)]
  · have h := fit_ok g.2.2.2.2 w hd
    rw [val_minus, val_sm, sub_div] at h
    norm_num only [Int.cast_ofNat] at h
    rwa [← mul_div_assoc, mul_comm (4:ℝ)]
end C8

def oneP : C1 := ⟨4800000000000,4800000000000⟩
def rowP (m : ℤ) : C1 := ⟨m*48000000,m*48000000⟩
def xp (p q : Pt) : C1 := (C1.mk p.x q.x).sm 100000
def yp (p q : Pt) : C1 := (C1.mk p.y q.y).sm 100000
def pp (p q : Pt) (r : ℤ) : C1 :=
  (oneP.sm 8).plus ((C1.mk p.y q.y).sm (800000-r))
theorem val_oneP (w : Weights) : oneP.val w = 1 := by
  simp only [oneP,C1.val,C1.atW,grid,← mul_add,w.sum]
  norm_num
theorem val_rowP (m : ℤ) (w : Weights) : (rowP m).val w = unitR m := by
  simp only [rowP,C1.val,C1.atW,grid,← mul_add,w.sum,unitR]
  push_cast
  ring
theorem val_xp (p q : Pt) (w : Weights) : (xp p q).val w = xW p q w := by
  simp only [xp,C1.val,C1.eval_sm,grid,xW]
  push_cast
  ring
theorem val_yp (p q : Pt) (w : Weights) : (yp p q).val w = yW p q w := by
  simp only [yp,C1.val,C1.eval_sm,grid,yW]
  push_cast
  ring
theorem val_pp (p q : Pt) (r : ℤ) (w : Weights) :
    (pp p q r).val w = 8+yW p q w*(8-unitR r) := by
  simp only [pp,C1.val_plus,C1.val_sm,val_oneP]
  simp only [C1.val,grid,yW,unitR]
  push_cast
  ring

end BinaryHan.Two.Cert
