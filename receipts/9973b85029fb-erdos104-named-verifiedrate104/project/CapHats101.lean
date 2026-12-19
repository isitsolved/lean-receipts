import CapJet101

/-!
# Translation-invariant tent functionals on a square

No positivity or bounded total variation is assumed. Addition and scaling
are needed only on Lipschitz functions; stability will be used later only
for uniformly Lipschitz, uniformly converging approximations.
-/
namespace CapHats101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

variable {f g : R → R → R} {D I : (R → R → R) → R} {C E r a w s h : R}

def Lip (C : R) (f : R → R → R) := 0 ≤ C ∧
  ∀ x y u v b, Box b (x-u) → Box b (y-v) → Box (C*b) (f x y-f u v)

def Local (r : R) (f : R → R → R) :=
  ∀ x y, f x y≠0 → Box r x ∧ Box r y

def Uniformly (F : Nat → R → R → R) (f : R → R → R) :=
  ∀ ε : R, 0<ε → ∃ N : Nat, ∀ n : Nat, N≤n → ∀ x y, Box ε (F n x y-f x y)

structure Algebra (D : (R → R → R) → R) : Prop where
  add : ∀ {C E : R} {f g}, Lip C f → Lip E g →
    D (fun x y => f x y+g x y) = D f + D g
  scale : ∀ {C : R} {f}, Lip C f → ∀ t : R, D (fun x y => t*f x y) = t*D f

def Stable (r : R) (D : (R → R → R) → R) :=
  ∀ {C f} {F : Nat → R → R → R}, Lip C f → Local r f →
    (∀ n, Lip C (F n)) → (∀ n, Local r (F n)) →
    Uniformly F f → Tends (fun n => D (F n)) (D f)

def Independent (r : R) (D : (R → R → R) → R) :=
  ∀ a w s h, Box r a → 0<w → w≤r → Box r s → 0<h → h≤r →
    D (xy a w s h) = D (xy 0 w 0 h)

theorem Lip.add (hf : Lip C f) (hg : Lip E g) :
    Lip (C+E) (fun x y => f x y+g x y) := by
  refine ⟨by have := hf.1;have := hg.1;grind,?_⟩
  intro x y u v b hb hb'
  have h₁ := hf.2 x y u v b hb hb'
  have h₂ := hg.2 x y u v b hb hb'
  unfold Box at *
  grind

theorem Lip.scale (hf : Lip C f) (t : R) :
    Lip ((1+t*t)*C) (fun x y => t*f x y) := by
  refine ⟨OrderedRing.mul_nonneg (by have := sq_nonneg t;grind) hf.1,?_⟩
  intro x y u v b hb hb'
  have h₁ := box_mul (scalar_box t) (hf.2 x y u v b hb hb')
  unfold Box at *
  grind

theorem Lip.weaken (hf : Lip C f) (h : C≤E) : Lip E f := by
  refine ⟨by have := hf.1;grind,?_⟩
  intro x y u v b hb hb'
  have h₁ := hf.2 x y u v b hb hb'
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right h (by unfold Box at hb;grind : 0≤b)
  unfold Box at *
  grind

theorem Local.weaken (hf : Local w f) (h : w≤r) : Local r f := by
  intro x y hx
  have hh := hf x y hx
  unfold Box at *
  grind

theorem lip_xy (hw : 0≤w) (hh : 0≤h) (a s : R) : Lip (w+h) (xy a w s h) := by
  refine ⟨by grind,?_⟩
  intro x y u v b hb hb'
  have ht (z t c : R) (hc : 0≤c) : Box c (tent t c z) := by
    have := tent_bounds hc t z
    unfold Box
    grind
  have h₁ := box_mul (tent_lip a w hb) (ht y s h hh)
  have h₂ := box_mul (ht u a w hw) (tent_lip s h hb')
  unfold xy
  unfold Box at *
  grind

theorem tent_refine (h x : R) (hh : 0≤h) :
    tent 0 (2*h) x = tent (-h) h x+2*tent 0 h x+tent h h x := by
  by_cases h₁ : x ≤ -h
  · unfold tent
    split <;> split <;> grind
  by_cases h₂ : x ≤ 0
  · unfold tent
    split <;> split <;> grind
  by_cases h₃ : x ≤ h
  · unfold tent
    split <;> split <;> grind
  unfold tent
  split <;> split <;> grind

theorem Algebra.blend (hd : Algebra D) {A B C : R} {f g i : R → R → R}
    (hf : Lip A f) (hg : Lip B g) (hi : Lip C i) :
    D (fun x y => f x y+2*g x y+i x y) = D f + 2*D g + D i := by
  rw [hd.add (hf.add (hg.scale 2)) hi,hd.add hf (hg.scale 2),hd.scale hg]

theorem refine_x (hd : Algebra D) (ht : Independent r D)
    (hw : 0<w) (hw' : w≤r) (hh : 0<h) (h' : h≤r) :
    D (xy 0 (2*w) 0 h) = 4*D (xy 0 w 0 h) := by
    have he : xy 0 (2*w) 0 h = fun x y =>
        xy (-w) w 0 h x y + 2 * xy 0 w 0 h x y + xy w w 0 h x y := by
      funext x y
      unfold xy
      rw [tent_refine w _ (by grind)]
      grind
    have hl := lip_xy (by grind : 0≤w) (by grind : 0≤h)
    have h₀ : Box r 0 := by unfold Box;grind
    rw [he,hd.blend (hl (-w) 0) (hl 0 0) (hl w 0),
      ht (-w) _ _ _ (by unfold Box;grind) hw hw' h₀ hh h',
      ht w _ _ _ (by unfold Box;grind) hw hw' h₀ hh h']
    grind

theorem refine_y (hd : Algebra D) (ht : Independent r D)
    (hw : 0<w) (hw' : w≤r) (hh : 0<h) (hh' : h≤r) :
    D (xy 0 w 0 (2*h)) = 4*D (xy 0 w 0 h) := by
  have he : xy 0 w 0 (2*h) = fun x y =>
      xy 0 w (-h) h x y + 2 * xy 0 w 0 h x y + xy 0 w h h x y := by
    funext x y
    unfold xy
    rw [tent_refine h _ (by grind)]
    grind
  have hl := lip_xy (by grind : 0≤w) (by grind : 0≤h)
  have h₀ : Box r 0 := by unfold Box;grind
  rw [he,hd.blend (hl 0 (-h)) (hl 0 0) (hl 0 h),
    ht _ _ (-h) _ h₀ hw hw' (by unfold Box;grind) hh hh',
    ht _ _ h _ h₀ hw hw' (by unfold Box;grind) hh hh']
  grind

theorem refine_both (hd : Algebra D) (ht : Independent r D)
    (hh : 0<h) (hh' : h≤r) :
    D (xy 0 h 0 h) = 16*D (xy 0 (h/2) 0 (h/2)) := by
  have hh₂ := halve h
  have h₁ : 0<h/2 := by grind
  have h₂ : h/2≤r := by grind
  have hx := refine_x hd ht h₁ h₂ hh hh'
  have hy := refine_y hd ht h₁ h₂ h₁ h₂
  rw [show 2*(h/2)=h by grind] at hx hy
  grind

theorem dyadic (hr : 0<r) (hd : Algebra D) (ht : Independent r D)
    (hi : Algebra I) (hu : Independent r I) (n : Nat)
    (ha : Box r a) (hs : Box r s) :
    D (xy a (width r n) s (width r n)) * I (xy 0 r 0 r) =
    I (xy a (width r n) s (width r n)) * D (xy 0 r 0 r) := by
  have pos := width_pos hr
  have bnd (n : Nat) : width r n ≤ r := width_antitone hr (Nat.zero_le n)
  rw [ht _ _ _ _ ha (pos n) (bnd n) hs (pos n) (bnd n),
      hu _ _ _ _ ha (pos n) (bnd n) hs (pos n) (bnd n)]
  induction n with
  | zero => rw [CapShift101.width];grind
  | succ n ih =>
    rw [CapShift101.width]
    rw [refine_both hd ht (pos n) (bnd n),refine_both hi hu (pos n) (bnd n)] at ih
    grind

theorem of_tangent {X Y Z Z' : R → R → R} {L M N K : R}
    (hm : Tangent r D X Y Z L M) (hm' : Tangent r I Y X Z' N K)
    (hd : Thin r D) (hi : Thin r I) : Independent r D := by
  intro a w s h ha hw hw' hs hh hh'
  have h₀ : Box r 0 := by unfold Box;grind
  have hx := tangent_slide hm hd ha hw hw' ha
  have hy := tangent_slide hm' hi hs hh hh' hs
  rw [show a-a=0 by grind] at hx
  rw [show s-s=0 by grind] at hy
  rw [hm.first _ _ _ _ (by unfold Box at *;grind) hw hw' hs hh hh',
    hm.first _ _ _ _ (by unfold Box at *;grind) hw hw' h₀ hh hh',hx,hy]

open CapContract101 in
theorem of_product {P : Type} {F : (P → R) → R} {U V : P → R}
    {X Y Z T : R → R → R} {L M N K q b c : R}
    (ha : Accumulates R) (h : Pattern r q F U V X Y Z T)
    (hm : CapSlide101.Product r D X Y Z L M) (hm' : CapSlide101.Product r I Y X Z N K)
    (hb : Box r b) (hc : Box r c) (hne : b≠0 ∨ c≠0)
    (hp : ∀ t : R, 0 < t → t ≤ r → 0 < F (hit U V b c t))
    (hn : ∀ t : R, 0 < t → t ≤ r → 0 ≤ X b t ∧ 0 ≤ Y c t)
    (hf : ∀ w, 0<w → w≤r → AtZero X w)
    (hg : ∀ w, 0<w → w≤r → AtZero Y w) :
    Independent r D := by
  intro a w s j hu hw hw' hs hj hj'
  have h₀ : Box r 0 := by unfold Box;grind
  have hx := (both_constant ha h hm hm' hb hc hne hp hn hw hw' (hf _ hw hw')
    (hg _ hw hw') hu hs).1
  have hy := (both_constant ha h hm hm' hb hc hne hp hn hj hj' (hf _ hj hj')
    (hg _ hj hj') hu hs).2
  rw [hm.first _ _ _ _ (by unfold Box at *;grind) hw (by grind) hs hj hj',
    hm.first _ _ _ _ (by unfold Box at *;grind) hw (by grind) h₀ hj hj',hx,hy]

end
end CapHats101

#print axioms CapHats101.dyadic
#print axioms CapHats101.of_tangent
#print axioms CapHats101.of_product
