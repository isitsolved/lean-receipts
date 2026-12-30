import RSegDefs
import Mathlib.Tactic.LinearCombination

/-! Coverage of a face by a path on its supporting line.
The intermediate vertices may occur in any order. -/
namespace BinaryHan.Two.Cert
noncomputable section

private def px (p : Pt) : ℝ := (p.x : ℝ)/48000000
private def py (p : Pt) : ℝ := (p.y : ℝ)/48000000
private def atPt (f : Face) (p : Pt) : ℝ := f.val (px p) (py p)

private lemma gap_eq (f : Face) (p : Pt) :
    (gap f p : ℝ) = 48000000*(atPt f p - unitR f.d) := by
  unfold gap atPt unitR Face.val px py
  push_cast
  ring

private lemma atPt_eq (f : Face) (p : Pt) (h : gap f p = 0) :
    atPt f p = unitR f.d := by
  have t := gap_eq f p
  rw [h, Int.cast_zero] at t
  linarith

private lemma atPt_lt (f : Face) (p q : Pt) (h : gap f p < gap f q) :
    atPt f p < atPt f q := by
  have t : (gap f p : ℝ) < (gap f q : ℝ) := by exact_mod_cast h
  rw [gap_eq, gap_eq] at t
  linarith

private lemma atPt_le (f : Face) (p : Pt) (h : gap f p ≤ 0) :
    atPt f p ≤ unitR f.d := by
  have t : (gap f p : ℝ) ≤ 0 := by exact_mod_cast h
  rw [gap_eq] at t
  linarith

private lemma face_at_weights (f : Face) (p q : Pt) (w : Weights) :
    f.val (xW p q w) (yW p q w) = atPt f p*w.a + atPt f q*w.b := by
  simp only [Face.val, atPt, xW, yW, C1.atW, px, py]
  ring

private lemma make_weights {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    ∃ w : Weights, a*w.a + b*w.b = t := by
  rcases lt_or_eq_of_le (ha.trans hb) with h | h
  · have d := sub_pos.mpr h
    refine ⟨⟨(b-t)/(b-a), (t-a)/(b-a),
      div_nonneg (sub_nonneg.mpr hb) d.le, div_nonneg (sub_nonneg.mpr ha) d.le, ?_⟩, ?_⟩
    · field_simp
      ring
    · dsimp only
      field_simp
      ring
  · refine ⟨⟨1,0,by norm_num, by norm_num, by norm_num⟩, ?_⟩
    simp only [mul_one, mul_zero, add_zero]
    linarith

variable {g : Pt → Pt → Bool} {F : ℝ → ℝ → Prop}

private lemma segment_reaches (hs : Holds g F) (f u : Face) (p q : Pt)
    (h : g p q = true) {a t : ℝ} (hp : atPt f p = a) (hq : atPt f q = a)
    (lo : atPt u p ≤ t) (hi : t ≤ atPt u q) :
    ∃ x y, F x y ∧ f.val x y = a ∧ u.val x y = t := by
  obtain ⟨w, hw⟩ := make_weights lo hi
  refine ⟨_, _, hs p q h w, ?_, ?_⟩
  · rw [face_at_weights, hp, hq, ← mul_add, w.sum, mul_one]
  · rwa [face_at_weights]

private lemma path_reaches (hs : Holds g F) (f u : Face) (p : Pt) (v : List Pt) (q : Pt)
    (h : path g p v q = true) {a t : ℝ} (hp : atPt f p = a) (hq : atPt f q = a)
    (hv : ∀ z ∈ v, atPt f z = a) (lo : atPt u p ≤ t) (hi : t ≤ atPt u q) :
    ∃ x y, F x y ∧ f.val x y = a ∧ u.val x y = t := by
  induction v generalizing p with
  | nil => exact segment_reaches hs f u p q h hp hq lo hi
  | cons z v ih =>
    rw [path, Bool.and_eq_true] at h
    have hz := hv z (List.mem_cons_self ..)
    rcases le_total t (atPt u z) with ht | ht
    · exact segment_reaches hs f u p z h.1 hp hz lo ht
    · exact ih z h.2 hz (fun a ha => hv a (List.mem_cons_of_mem _ ha)) ht

/-- Equality of the two-by-two cross products along a line. -/
private lemma along_line (f u v : Face) (p q : Pt)
    (hf : f.a ≠ 0 ∨ f.b ≠ 0) (hp : atPt f p = atPt f q)
    {x y : ℝ} (hx : f.val x y = atPt f q) :
    (u.val x y - atPt u q)*(atPt v p - atPt v q) =
    (atPt u p - atPt u q)*(v.val x y - atPt v q) := by
  have hdet : (x-px q)*(py p-py q) - (y-py q)*(px p-px q) = 0 := by
    unfold atPt Face.val at hp hx
    rcases hf with ha | hb
    · have ha' : (f.a : ℝ) ≠ 0 := by exact_mod_cast ha
      apply mul_left_cancel₀ ha'
      linear_combination (py p-py q)*hx - (y-py q)*hp
    · have hb' : (f.b : ℝ) ≠ 0 := by exact_mod_cast hb
      apply mul_left_cancel₀ hb'
      linear_combination (x-px q)*hp - (px p-px q)*hx
  unfold atPt Face.val
  linear_combination ((u.a : ℝ)*v.b - (u.b : ℝ)*v.a)*hdet

private lemma atPt_injective (f u : Face) (p q : Pt)
    (hf : f.a ≠ 0 ∨ f.b ≠ 0) (hp : atPt f p = atPt f q) (hu : atPt u p < atPt u q)
    {x y x' y' : ℝ} (hx : f.val x y = atPt f q) (hx' : f.val x' y' = atPt f q)
    (he : u.val x y = u.val x' y') : x=x' ∧ y=y' := by
  have h (v : Face) : v.val x y = v.val x' y' := by
    have h1 := along_line f u v p q hf hp hx
    have h2 := along_line f u v p q hf hp hx'
    rw [he] at h1
    have eq := mul_left_cancel₀ (sub_ne_zero.mpr hu.ne) (h1.symm.trans h2)
    linarith only [eq]
  exact ⟨by simpa [Face.val] using h ⟨1,0,0⟩, by simpa [Face.val] using h ⟨0,1,0⟩⟩

/-- A certified path reaches every point of the indicated face.
The two witnesses bound its projection along the supporting line. -/
theorem hold_face (hs : Holds g F) {l : List Face} {f : Face}
    (p : Pt) (v : List Pt) (q : Pt) (h : covers l f p v q && path g p v q)
    {x y : ℝ} (hi : Inside l x y) (he : unitR f.d = f.val x y) : F x y := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, and_assoc] at h
  obtain ⟨hp, hq, hv, ⟨u, hu, hu0, hu1⟩, ⟨z, hz, hz0, hz1⟩, hf, ht⟩ := h
  have ep := atPt_eq f p hp
  have eq := atPt_eq f q hq
  have hup := atPt_lt u p q hu1
  have hzp := atPt_lt z q p hz1
  have lo := (atPt_le u p hu0).trans (hi u hu)
  have zlo := (atPt_le z q hz0).trans (hi z hz)
  have hi' : u.val x y ≤ atPt u q := by
    have hmul := along_line f u z p q hf (ep.trans eq.symm) (he.symm.trans eq.symm)
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hup.le) (sub_nonneg.mpr zlo)
    rw [← hmul] at hn
    by_contra! hc
    exact (not_lt_of_ge hn) (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hzp))
  obtain ⟨a, b, hab, hfa, hua⟩ :=
    path_reaches hs f u p v q ht ep eq (fun t h => atPt_eq f t (hv t h)) lo hi'
  obtain ⟨rfl, rfl⟩ := atPt_injective f u p q hf (ep.trans eq.symm) hup
    (hfa.trans eq.symm) (he.symm.trans eq.symm) hua
  exact hab

/-- One-dimensional coverage requires no restriction on the intermediate ordinates. -/
theorem hold_z (hs : Holds g F) (a b : ℤ) (v : List Pt)
    (h : path g ⟨480*a,0⟩ v ⟨480*b,0⟩) {x : ℝ} (hi : Span a b x) : ∃ y, F x y := by
  let f : Face := ⟨0,0,0⟩
  let u : Face := ⟨1,0,0⟩
  have hf (p : Pt) : atPt f p = 0 := by simp [f, atPt, Face.val]
  have hlo : atPt u ⟨480*a,0⟩ ≤ x := by
    simp [u, atPt, Face.val, px]
    linarith [hi.1]
  have hhi : x ≤ atPt u ⟨480*b,0⟩ := by
    simp [u, atPt, Face.val, px]
    linarith [hi.2]
  obtain ⟨x', y, hxy, _, hu⟩ :=
    path_reaches hs f u _ v _ h (hf _) (hf _) (fun t _ => hf t) hlo hhi
  have he : x'=x := by simpa [u, Face.val] using hu
  exact ⟨y, he ▸ hxy⟩

end
end BinaryHan.Two.Cert
