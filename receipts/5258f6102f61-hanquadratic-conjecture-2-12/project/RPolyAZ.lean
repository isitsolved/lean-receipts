import RPolyDefs

/-! Interpolation along straight slices of the state polygons. -/
noncomputable section
namespace BinaryHan.Two

private lemma span_bounds {l h : ℤ} {x : ℝ} (hx : Span l h x) :
    unitR l ≤ x ∧ x ≤ unitR h := by
  unfold unitR
  rcases hx with ⟨hl,hh⟩
  constructor <;> linarith

private lemma betweenA {i : Row} {u l h x : ℝ} (a : InA i u l) (b : InA i u h)
    (h₁ : l ≤ x) (h₂ : x ≤ h) : InA i u x := by
  rcases a with ⟨hu,⟨al,_⟩,⟨ar,_⟩⟩
  rcases b with ⟨_,⟨_,bl⟩,⟨_,br⟩⟩
  exact ⟨hu,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private lemma betweenB {i : Row} {t l h x : ℝ} (a : InB i t l) (b : InB i t h)
    (h₁ : l ≤ x) (h₂ : x ≤ h) : InB i t x := by
  rcases a with ⟨ht,⟨al,_⟩,⟨am,_⟩,⟨ar,_⟩⟩
  rcases b with ⟨_,⟨_,bl⟩,⟨_,bm⟩,⟨_,br⟩⟩
  exact ⟨ht,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private lemma incE {z a b : ℝ} (ha : 0 < (3-a)*z+3*a+1)
    (hb : 0 < (3-b)*z+3*b+1) (hab : a ≤ b) : E a z ≤ E b z := by
  unfold E
  apply (div_le_div_iff₀ ha hb).2
  have h := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (z+1))
  linarith only [h,hab]

private lemma incB {y a b : ℝ} (ha : 0 < y+a) (hb : 0 < y+b)
    (hab : a ≤ b) : B y a ≤ B y b := by
  unfold B
  apply (div_le_div_iff₀ ha hb).2
  linarith only [hab,mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg y)]

private lemma denomA {y p : ℝ} (hp : 3 < p) (hy : 0 < y+p) :
    0 < (3-B y p)*(-y)+3*B y p+1 := by
  have h : 0 < (p-3)*(y^2+1) :=
    mul_pos (sub_pos.mpr hp) (by nlinarith)
  have ht : B y p * (y+p) = y*p-1 := div_mul_cancel₀ _ hy.ne'
  apply pos_of_mul_pos_left _ hy.le
  linarith only [h,ht,congrArg (fun t => y*t) ht]

private lemma alongA {i e : Row} {y l h x : ℝ}
    (gl : GoodA i e y l) (gh : GoodA i e y h) (hl : l ≤ x) (hh : x ≤ h) :
    GoodA i e y x := by
  have hp : 3 < x := lt_of_lt_of_le gl.1 hl
  have hy : 0 < y+x := lt_of_lt_of_le gl.2.1 (add_le_add_right hl y)
  have l1 := incB gl.2.1 hy hl
  have h1 := incB hy gh.2.1 hh
  have d := denomA hp hy
  refine ⟨hp,hy,⟨?_,?_⟩,?_⟩
  · linarith only [l1,gl.2.2.1.1]
  · linarith only [h1,gh.2.2.1.2]
  · exact betweenA gh.2.2.2 gl.2.2.2
      (neg_le_neg (incE d (denomA gh.1 gh.2.1) h1))
      (neg_le_neg (incE (denomA gl.1 gl.2.1) d l1))

theorem insideA {i e : Row} (h : EdgeA i e) {y u r : ℝ} (hr : Span i.ql i.qh r)
    (hrim : ∃ a b, Rim (faceA i) y a ∧ Rim (faceA i) y b ∧ a ≤ u ∧ u ≤ b) :
    GoodA i e y (8+u*(8-r)) := by
  obtain ⟨a,b,ha,hb,hu,hv⟩ := hrim
  obtain ⟨hl,hh⟩ := span_bounds hr
  have atR (v : ℝ) (hv : Rim (faceA i) y v) : GoodA i e y (8+v*(8-r)) := by
    have p := h y v hv _ (Or.inl rfl)
    have q := h y v hv _ (Or.inr rfl)
    rcases le_total 0 v with pos|neg
    · exact alongA q p (by nlinarith only [pos,hh]) (by nlinarith only [pos,hl])
    · exact alongA p q (by nlinarith only [neg,hl]) (by nlinarith only [neg,hh])
  rcases le_total 0 (8-r) with pos|neg
  · exact alongA (atR a ha) (atR b hb)
      (add_le_add_right (mul_le_mul_of_nonneg_right hu pos) _)
      (add_le_add_right (mul_le_mul_of_nonneg_right hv pos) _)
  · exact alongA (atR b hb) (atR a ha)
      (add_le_add_right (mul_le_mul_of_nonpos_right hv neg) _)
      (add_le_add_right (mul_le_mul_of_nonpos_right hu neg) _)

theorem insideZ {i e o : Row} (h : EndZ i e o) {z m : ℝ}
    (hz : Span i.zl i.zh z) (hm : Span i.ml i.mh m) : GoodZ e o z m := by
  obtain ⟨hl,hh⟩ := span_bounds hm
  have a := h z hz _ (Or.inl rfl)
  have b := h z hz _ (Or.inr rfl)
  have d : 0 < (3-m)*z+3*m+1 := by
    rcases le_total z 3 with r|r
    · nlinarith only [r,hl,a.1]
    · nlinarith only [r,hh,b.1]
  have l := incE a.1 d hl
  have u := incE d b.1 hh
  refine ⟨d,betweenB a.2.1 b.2.1 l u,?_⟩
  rcases le_total 0 (V z) with pos|neg
  · exact betweenA a.2.2 b.2.2 (by nlinarith only [pos,l]) (by nlinarith only [pos,u])
  · exact betweenA b.2.2 a.2.2 (by nlinarith only [neg,u]) (by nlinarith only [neg,l])

end BinaryHan.Two
