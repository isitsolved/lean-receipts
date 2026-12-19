import CapSlide101

/-!
# The support contraction for the positive four-direction model

Use tents throughout; no approximation of a conditional probability.
The local pair identities give support implications by comparison of
two product tents. A nonzero orbit supplies arbitrarily small periods.
-/
namespace CapContract101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapStrip101 CapSlide101

variable {R P : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {s h a w r q : R} {U V W : P → R}
  {X Y Z : R → R → R} {D : (P → R) → R}

noncomputable def hit (U V : P → R) (a s h : R) (p : P) :=
  tent a h (U p)*tent s h (V p)

def Increasing (D : (P → R) → R) :=
  ∀ U V W : P → R, ∀ a s h b k : R, (∀ p, hit U V a s h p ≤ hit W V b s k p) →
    D (hit U V a s h) ≤ D (hit W V b s k)

def ViewPair (r : R) (D : (P → R) → R) (U V : P → R) (X Y : R → R → R) :=
  ∃ c : R, 0 < c ∧ ∀ a s h : R, Box r a → Box r s → 0 < h → h ≤ r →
    D (hit U V a s h)=c*X a h*Y s h

theorem quarter_width (h : R) : 4*(h/4)=h := by
  have := Field.div_mul_cancel (x := h) (by grind : (4:R) ≠ 0)
  grind

theorem compare {b : R} (hh : 0 < h)
    (hv : ∀ p, Box (h/4) (U p-a) → Box (h/4) (V p-s) → Box (2*(h/4)) (W p-b)) :
    ∀ p, hit U V a s (h/4) p ≤ hit W V b s h p := by
  intro p
  have h₀ := quarter_width h
  have h₁ := tent_bounds (by grind : 0 ≤ h/4) a (U p)
  have h₂ := tent_bounds (by grind : 0 ≤ h/4) s (V p)
  have h₃ := OrderedRing.mul_nonneg (tent_bounds (by grind : 0 ≤ h) b (W p)).1
    (tent_bounds (by grind : 0 ≤ h) s (V p)).1
  unfold hit
  by_cases hu : tent a (h/4) (U p)=0
  · rw [hu]; grind
  by_cases hs : tent s (h/4) (V p)=0
  · rw [hs]; grind
  have hp := hv p (tent_mem hu) (tent_mem hs)
  have hq := tent_mem hs
  have hm : h/4 ≤ tent b h (W p) := by
    apply tent_high <;> unfold Box at hp <;> try unfold Box
    all_goals grind
  have hn : h/4 ≤ tent s h (V p) := by
    apply tent_high <;> unfold Box at hq <;> try unfold Box
    all_goals grind
  exact mul_le h₁.1 h₂.1 (by grind) (by grind)

theorem transfer {b : R} (hd : Increasing D) (ha : Box r a) (hs : Box r s) (hb : Box r b)
    (hu : ViewPair r D U V X Y) (hw : ViewPair r D W V Z Y)
    (hx : Support r X a) (hy : Support r Y s)
    (hv : ∀ p d, 0 ≤ d → Box d (U p-a) → Box d (V p-s) → Box (2*d) (W p-b)) :
    Support r Z b := by
  obtain ⟨c,hc,he⟩ := hu
  obtain ⟨e,he',hf⟩ := hw
  intro h hh hh'
  have h₀ := quarter_width h
  have h₁ : 0 < h/4 := by grind
  have h₂ : h/4 ≤ r := by grind
  have hp := hd U V W a s (h/4) b h (compare hh (fun p => hv p _ (by grind)))
  rw [he _ _ _ ha hs h₁ h₂,hf _ _ _ hb hs hh hh'] at hp
  have h₃ := OrderedRing.mul_pos (OrderedRing.mul_pos hc (hx _ h₁ h₂)) (hy _ h₁ h₂)
  have h₄ := OrderedRing.mul_pos he' (hy _ hh hh')
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : Z b h ≤ 0)
    (by grind : 0 ≤ e*Y s h)
  grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem ViewPair.flip (h : ViewPair r D U V X Y) : ViewPair r D V U Y X := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,?_⟩
  intro a s h ha hs hh hh'
  have hf : hit V U a s h=hit U V s a h := by
    funext p
    unfold hit
    grind
  rw [hf,he _ _ _ hs ha hh hh']
  grind

structure Pattern (r q : R) (D : (P → R) → R) (U V : P → R) (X Y Z T : R → R → R) : Prop where
  mono : Increasing D
  low : 0 < q
  high : q < 1
  zeroX : Support r X 0
  zeroY : Support r Y 0
  xy : ViewPair r D U V X Y
  zy : ViewPair r D (fun p => U p+V p) V Z Y
  zx : ViewPair r D (fun p => U p+V p) U Z X
  wy : ViewPair r D (fun p => U p+q*V p) V T Y
  wx : ViewPair r D (fun p => U p+q*V p) U T X

variable {T : R → R → R}

theorem Pattern.right (h : Pattern r q D U V X Y Z T) (ha : Box r a) (hx : Support r X a) :
    Support r Y a := by
  have hz : Support r Z a := transfer h.mono ha (by unfold Box at ha ⊢; grind) ha
    h.xy h.zy hx h.zeroY (by intro p b hb h₁ h₂; unfold Box at *; grind)
  exact transfer h.mono ha (by unfold Box at ha ⊢; grind) ha
    h.zx h.xy.flip hz h.zeroX (by intro p b hb h₁ h₂; unfold Box at *; grind)

theorem Pattern.left (h : Pattern r q D U V X Y Z T) (ha : Box r a) (hy : Support r Y a) :
    Support r X a := by
  have hz : Support r Z a := transfer h.mono ha (by unfold Box at ha ⊢; grind) ha
    h.xy.flip h.zx hy h.zeroX (by intro p b hb h₁ h₂; unfold Box at *; grind)
  exact transfer h.mono ha (by unfold Box at ha ⊢; grind) ha
    h.zy h.xy hz h.zeroY (by intro p b hb h₁ h₂; unfold Box at *; grind)

theorem Pattern.step (h : Pattern r q D U V X Y Z T) (ha : Box r a) (hy : Support r Y a) :
    Box r (q*a) ∧ Support r Y (q*a) := by
  have hq : Box 1 q := by have := h.low; have := h.high; unfold Box; grind
  have hb : Box r (q*a) := by
    have := box_mul hq ha
    unfold Box at *
    grind
  have ht : Support r T (q*a) := transfer h.mono ha (by unfold Box at ha ⊢; grind) hb
    h.xy.flip h.wx hy h.zeroX (by
      intro p b hb h₁ h₂
      have := box_mul hq h₁
      unfold Box at *
      grind)
  have hx : Support r X (q*a) := transfer h.mono hb (by unfold Box at ha ⊢; grind) hb
    h.wy h.xy ht h.zeroY (by
      intro p b hb h₁ h₂
      have := box_mul hq h₂
      unfold Box at *
      grind)
  exact ⟨hb,h.right hb hx⟩

theorem above (ha : Accumulates R) {e : R} (he : 0 < e) (r : R) :
    ∃ n : Nat, r < cnt R n*e := by
  obtain ⟨n,hn⟩ := exists_upper ha (r/e)
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hn (by grind : 0 ≤ e)
  have he' := Field.div_mul_cancel (x := r) (by grind : e≠0)
  exact ⟨n+1,by rw [cnt_succ]; grind⟩

theorem tiny (ha : Accumulates R) (h : Pattern r q D U V X Y Z T)
    (hb : Box r a) (hn : a≠0) (hy : Support r Y a) {ε : R} (he : 0 < ε) :
    ∃ s, s≠0 ∧ Box r s ∧ Support r Y s ∧ Box ε s := by
  apply Classical.byContradiction
  intro hbad
  let d := (1-q)*ε
  have hd : 0 < d := OrderedRing.mul_pos (by have := h.high; grind) he
  obtain ⟨N,hN⟩ := above ha hd r
  have go (n : Nat) : ∃ s, s≠0 ∧ Box r s ∧ Support r Y s ∧ Box (r-cnt R n*d) s := by
    induction n with
    | zero => exact ⟨a,hn,hb,hy,by rw [cnt_zero]; unfold Box at hb ⊢; grind⟩
    | succ n ih =>
      obtain ⟨s,hs,hr,hu,hb⟩ := ih
      have hx : ¬Box ε s := fun hv => hbad ⟨s,hs,hr,hu,hv⟩
      obtain ⟨hp,hp'⟩ := h.step hr hu
      refine ⟨q*s,?_,hp,hp',?_⟩
      · have hi := Field.mul_inv_cancel (by have := h.low; grind : q≠0)
        intro heq
        have := congrArg (fun a => a*q⁻¹) heq
        grind
      rw [cnt_succ]
      have hp₁ {b : R} (hb' : 0 ≤ b) := OrderedRing.mul_nonneg (by have := h.low; grind : 0 ≤ q) hb'
      have hp₂ {b : R} (hb' : 0 ≤ b) := OrderedRing.mul_nonneg (by have := h.high; grind : 0 ≤ 1-q) hb'
      unfold Box at hx hb ⊢
      unfold d at hb ⊢
      by_cases ht : ε ≤ s
      · have := hp₁ (by grind : 0 ≤ s)
        have := hp₂ (by grind : 0 ≤ s-ε)
        grind
      · have := hp₁ (by grind : 0 ≤ -s)
        have := hp₂ (by grind : 0 ≤ -s-ε)
        grind
  obtain ⟨_,_,_,_,h₀⟩ := go N
  unfold Box at h₀
  grind

def AtZero (X : R → R → R) (w : R) :=
  ∀ b : R, 0 < b → ∃ ε : R, 0 < ε ∧ ∀ u : R, Box ε u → Box b (X u w-X 0 w)

theorem approach (ha : Accumulates R) {f : R → R} {ε : R} (hs : s ≠ 0)
    (he : Box ε s) (hv : ∀ x, Box r x → f (x-s)=f x)
    (hx : Box r a) : ∃ u : R, Box ε u ∧ f u=f a := by
  have h' : ∃ p : R, 0 < p ∧ p ≤ ε ∧ (s=p ∨ s= -p) := by
    unfold Box at he
    by_cases h : 0 < s
    · exact ⟨s,h,by grind,.inl rfl⟩
    · exact ⟨-s,by grind,by grind,.inr (by grind)⟩
  obtain ⟨p,hp,hp',ht⟩ := h'
  obtain ⟨N,hN⟩ := above ha hp r
  apply Classical.byContradiction
  intro hbad
  have go (n : Nat) : ∃ x : R, Box r x ∧ f x=f a ∧ Box (r-cnt R n*p) x := by
    induction n with
    | zero => exact ⟨a,hx,rfl,by rw [cnt_zero]; unfold Box at hx ⊢; grind⟩
    | succ n ih =>
      obtain ⟨x,h₁,h₂,h₃⟩ := ih
      have h₄ : ¬Box ε x := fun hh => hbad ⟨x,hh,h₂⟩
      unfold Box at h₁ h₃ h₄
      rw [cnt_succ]
      by_cases h : 0 ≤ x
      · refine ⟨x-p,by unfold Box; grind,?_,by unfold Box; grind⟩
        rcases ht with ht|ht
        · have := hv x h₁
          grind
        · have := hv (x-p) (by unfold Box; grind)
          have heq : x-p-s=x := by grind
          rw [heq] at this
          grind
      · refine ⟨x+p,by unfold Box; grind,?_,by unfold Box; grind⟩
        rcases ht with ht|ht
        · have := hv (x+p) (by unfold Box; grind)
          have heq : x+p-s=x := by grind
          rw [heq] at this
          grind
        · have := hv x h₁
          have heq : x-s=x+p := by grind
          rw [heq] at this
          grind
  obtain ⟨_,_,_,h₀⟩ := go N
  unfold Box at h₀
  grind

theorem all_translations (ha : Accumulates R) (hf : AtZero X w) (hb : Box r a)
    (ht : ∀ ε : R, 0 < ε → ∃ s, s≠0 ∧ Box ε s ∧
      ∀ x, Box r x → X (x-s) w=X x w) :
    X a w=X 0 w := by
  suffices hh : X a w-X 0 w=0 by grind
  apply zero_box
  intro b hb'
  obtain ⟨ε,he,hh⟩ := hf b hb'
  obtain ⟨s,hs,hs',hh'⟩ := ht ε he
  obtain ⟨u,hu,heq⟩ := approach (f := fun x => X x w) ha hs hs' hh' hb
  rw [← heq]
  exact hh u hu

theorem positive_constant (ha : Accumulates R) (h : Pattern r q D U V X Y Z T)
    {F : (R → R → R) → R} {L M : R} (hm : CapSlide101.Product r F X Y Z L M)
    {b : R} (hb : Box r b) (hn : b ≠ 0) (hy : Support r Y b)
    (hw : 0 < w) (hw' : w ≤ r) (hf : AtZero X w) (hx : Box r a) :
    X a w=X 0 w := by
  apply all_translations ha hf hx
  intro ε he
  obtain ⟨s,hs,hr,hy',hh⟩ := tiny ha h hb hn hy he
  exact ⟨s,hs,hh,fun _ hx' => product_slide hm hy' h.zeroY hx' hw hw' hr⟩

theorem support_from_point (h : Pattern r q D U V X Y Z T)
    (hx : Box r a) (hy : Box r s)
    (hp : ∀ t : R, 0 < t → t ≤ r → 0 < D (hit U V a s t))
    (hn : ∀ t : R, 0 < t → t ≤ r → 0 ≤ X a t ∧ 0 ≤ Y s t) :
    Support r X a ∧ Support r Y s := by
  obtain ⟨c,hc,he⟩ := h.xy
  have go (t : R) (ht : 0 < t) (ht' : t ≤ r) : 0 < X a t ∧ 0 < Y s t := by
    have h₁ := hp t ht ht'
    have h₂ := hn t ht ht'
    rw [he _ _ _ hx hy ht ht'] at h₁
    by_cases hx' : X a t=0
    · rw [hx'] at h₁; grind
    by_cases hy' : Y s t=0
    · rw [hy'] at h₁; grind
    grind
  exact ⟨fun t ht ht' => (go t ht ht').1,fun t ht ht' => (go t ht ht').2⟩

/-- The positive-model translations from one actual nearby nonzero
support point. Both coordinate responses are constant in the center. -/
theorem both_constant (ha : Accumulates R) (h : Pattern r q D U V X Y Z T)
    {F H : (R → R → R) → R} {L M N K : R}
    (hm : CapSlide101.Product r F X Y Z L M) (hm' : CapSlide101.Product r H Y X Z N K)
    {b c : R} (hb : Box r b) (hc : Box r c) (hne : b≠0 ∨ c≠0)
    (hp : ∀ t : R, 0 < t → t ≤ r → 0 < D (hit U V b c t))
    (hn : ∀ t : R, 0 < t → t ≤ r → 0 ≤ X b t ∧ 0 ≤ Y c t)
    (hw : 0 < w) (hw' : w ≤ r)
    (hf : AtZero X w) (hg : AtZero Y w) (hx : Box r a) (hy : Box r s) :
    X a w=X 0 w ∧ Y s w=Y 0 w := by
  obtain ⟨hu,hv⟩ := support_from_point h hb hc hp hn
  have he : ∃ b, Box r b ∧ b ≠ 0 ∧ Support r Y b := by
    rcases hne with h'|h'
    · exact ⟨b,hb,h',h.right hb hu⟩
    · exact ⟨c,hc,h',hv⟩
  obtain ⟨u,hu',hu₀,hu₁⟩ := he
  refine ⟨positive_constant ha h hm hu' hu₀ hu₁ hw hw' hf hx,?_⟩
  apply all_translations ha hg hy
  intro ε he
  obtain ⟨v,hv₀,hv₁,hv₂,hv₃⟩ := tiny ha h hu' hu₀ hu₁ he
  exact ⟨v,hv₀,hv₃,fun _ hx' => product_slide hm' (h.left hv₁ hv₂) h.zeroX hx' hw hw' hv₁⟩

end CapContract101

#print axioms CapContract101.transfer
#print axioms CapContract101.Pattern.step
#print axioms CapContract101.tiny
#print axioms CapContract101.approach
#print axioms CapContract101.positive_constant
#print axioms CapContract101.support_from_point
#print axioms CapContract101.both_constant
