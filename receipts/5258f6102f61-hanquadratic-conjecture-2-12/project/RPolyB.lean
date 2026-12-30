import RPolyDefs

/-! The remaining image is monotone on each slice with t(z+2) fixed. -/
noncomputable section
namespace BinaryHan.Two

theorem Bmono {m z m' z' : ℝ} (h : 0 < m+z) (hm : m ≤ m') (hz : z ≤ z') :
    B m z ≤ B m' z' := by
  have h₁ : 0 < m'+z := by linarith
  have h₂ : 0 < m'+z' := by linarith
  apply le_trans (b:=B m' z)
  · unfold B
    apply (div_le_div_iff₀ h h₁).2
    linarith only [hm,mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg z)]
  · unfold B
    apply (div_le_div_iff₀ h₁ h₂).2
    linarith only [hz,mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg m')]

private lemma decRatio {m z m' z' : ℝ} (h : 0 < m+z) (hp : -2 < z)
    (hm : m ≤ m') (hz : z ≤ z') (hq : B m' z' < 3) :
    (8-B m' z')/(z'+2) ≤ (8-B m z)/(z+2) := by
  have h₁ : 0 < z+2 := by linarith
  have h₂ : 0 < z'+2 := by linarith
  have h₃ := Bmono h hm hz
  apply (div_le_div_iff₀ h₂ h₁).2
  exact mul_le_mul (by linarith) (by linarith) h₁.le (by linarith)

private lemma oddInc {x a b : ℝ} (ha : 0 < 5+(x-2)*a)
    (hb : 0 < 5+(x-2)*b) (hab : a ≤ b) : Zodd x a ≤ Zodd x b := by
  unfold Zodd
  apply add_le_add_right
  apply (div_le_div_iff₀ ha hb).2
  linarith only [hab,mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (x-1))]

private lemma withinOdd {o : Row} {x l h v : ℝ} (a : GoodB o x l) (b : GoodB o x h)
    (hl : l ≤ v) (hh : v ≤ h) : GoodB o x v := by
  have hv : 0 < 5+(x-2)*v := by
    rcases le_total 2 x with hx|hx
    · nlinarith only [hx,hl,a.1]
    · nlinarith only [hx,hh,b.1]
  have lo := oddInc a.1 hv hl
  have hi := oddInc hv b.1 hh
  rcases a.2 with ⟨ht,⟨al,_⟩,⟨am,_⟩,⟨ar,_⟩⟩
  rcases b.2 with ⟨_,⟨_,bl⟩,⟨_,bm⟩,⟨_,br⟩⟩
  exact ⟨hv,ht,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩

theorem insideB {i o : Row} (h : EdgeB i o) {z t m : ℝ}
    (h0 : -2 < unitR i.zl) (h1 : 0 < unitR i.ml + unitR i.zl)
    (h2 : B (unitR i.mh) (unitR i.zh) < 3)
    (hz : Span i.zl i.zh z) (hm : Span i.ml i.mh m)
    (hi : ∀ z t : ℝ, Inside (faceB i) z t ↔ InB i t z)
    (hrim : ∃ a b c d, Rim (faceB i) a b ∧ Rim (faceB i) c d ∧
      b*(a+2) = t*(z+2) ∧ d*(c+2) = t*(z+2) ∧ a ≤ z ∧ z ≤ c) :
    GoodB o (2+t*(z+2)) ((8-B m z)/(z+2)) := by
  obtain ⟨a,b,c,d,ra,rc,ab,cd,az,zc⟩ := hrim
  have al : unitR i.zl ≤ a := by
    have ha := ((hi a b).1 ra.1).2.2.1.1
    unfold unitR
    linarith
  have ch : c ≤ unitR i.zh := by
    have hc := ((hi c d).1 rc.1).2.2.1.2
    unfold unitR
    linarith
  have zl : unitR i.zl ≤ z := by unfold unitR; linarith only [hz.1]
  have zh : z ≤ unitR i.zh := by unfold unitR; linarith only [hz.2]
  have ml : unitR i.ml ≤ m := by unfold unitR; linarith only [hm.1]
  have mh : m ≤ unitR i.mh := by unfold unitR; linarith only [hm.2]
  have qa : B m z < 3 := lt_of_le_of_lt (Bmono (by linarith) mh zh) h2
  have qb : B (unitR i.mh) c < 3 :=
    lt_of_le_of_lt (Bmono (by linarith) le_rfl ch) h2
  have L := h c d rc _ (Or.inr rfl)
  have H := h a b ra _ (Or.inl rfl)
  rw [cd] at L
  rw [ab] at H
  exact withinOdd L H (decRatio (by linarith) (by linarith) mh zc qb)
    (decRatio (by linarith) (by linarith) ml az qa)

end BinaryHan.Two
