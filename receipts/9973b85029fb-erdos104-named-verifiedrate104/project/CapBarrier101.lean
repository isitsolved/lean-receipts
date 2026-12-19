import CapSupply101

/-!
# A count-scale potential for the genuine quadtree

The dyadic rational potential of CapPotential101 is re-established over
the actual ordered field of the geometry. No scalar coercion, logarithm
or auxiliary tree is needed. The variable t is the expected count for
an area-uniform law on this tile.
-/
namespace CapBarrier101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem cancel_right {x y t : R} (h : x*t ≤ y*t) (ht : 0<t) : x≤y :=
  le_mul_cancel ht (by grind)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count_pow (n : Nat) : cnt R (2^(n+1))=2*cnt R (2^n) := by
  rw [Nat.pow_succ,cnt_mul]
  have h₂ : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero]; grind
  rw [h₂]
  grind

theorem count_pow_one (n : Nat) : 1 ≤ cnt R (2^n) := by
  have h₀ := cnt_mono (R := R) (by exact Nat.pow_pos (by decide) : 1 ≤ 2^n)
  rw [cnt_succ,cnt_zero] at h₀
  grind

private def ratio (x t : R) : R := x / (x+t)
private def term (x t : R) : R := x * ratio x t
private def slope (x t : R) : R := 2 * ratio x t - ratio x t * ratio x t

private theorem ratio_id {x t : R} (hx : 0 ≤ x) (ht : 0 < t) :
    ratio x t * (x+t) = x :=
  Field.div_mul_cancel (by grind)

private theorem ratio_bounds {x t : R} (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ ratio x t ∧ ratio x t ≤ 1 := by
  have he := ratio_id hx ht
  constructor
  · apply cancel_right _ (by grind : 0 < x+t)
    grind
  · apply cancel_right _ (by grind : 0 < x+t)
    grind

private theorem ratio_gap {x t : R} (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ ratio x t - ratio x (2*t) := by
  have h₁ := ratio_id hx ht
  have ht' : 0 < 2*t := by grind
  have h₂ := ratio_id hx ht'
  have h₃ := OrderedRing.mul_nonneg (ratio_bounds hx ht').1 (by grind : 0 ≤ t)
  apply cancel_right _ (by grind : 0 < x+t)
  grind

private theorem curvature {x t : R} (hx : 0 ≤ x) (ht : 0 < t) :
    (1-ratio x t)*(1-ratio x t)*x ≤ 2*t*(ratio x t-ratio x (2*t)) := by
  have h₁ := ratio_id hx ht
  have h₂ := ratio_id hx (by grind : 0 < 2*t)
  have h₃ := OrderedRing.mul_nonneg (ratio_bounds hx ht).1
    (OrderedRing.mul_nonneg (by grind : 0 ≤ t) (ratio_gap hx ht))
  have he : 2*t*(ratio x t-ratio x (2*t)) -
      (1-ratio x t)*(1-ratio x t)*x =
      ratio x t * (t * (ratio x t - ratio x (2*t))) := by grind
  grind

private theorem tangent {x z t : R} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 < t) :
    (term z t - term x t - slope x t * (z-x)) * (z+t) =
      (1-ratio x t)*(1-ratio x t)*((z-x)*(z-x)) := by
  have h₁ := ratio_id hx ht
  have h₂ := ratio_id hz ht
  unfold term slope
  grind


private theorem step {x z t e : R} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 < t)
    (he : 0 ≤ e) (hpay : (z-x)*(z-x) ≤ x*e) :
    term z t ≤ term x t + slope x t * (z-x) + 2*e*(ratio x t-ratio x (2*t)) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hpay (sq_nonneg (1-ratio x t))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (curvature hx ht) he
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (by grind : t ≤ z+t)
    (OrderedRing.mul_nonneg (by grind : 0 ≤ 2*e) (ratio_gap hx ht))
  have hid := tangent hx hz ht
  apply cancel_right _ (by grind : 0 < z+t)
  grind

def potential : Nat → R → R → R
  | 0, _, _ => 0
  | n+1, x, t => term x t + potential n x (2*t)

private def gradient : Nat → R → R → R
  | 0, _, _ => 0
  | n+1, x, t => slope x t + gradient n x (2*t)

private theorem sum_step {x z t e : R} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 < t)
    (he : 0 ≤ e) (hpay : (z-x)*(z-x) ≤ x*e) (n : Nat) :
    potential n z t ≤ potential n x t + gradient n x t * (z-x) + 2*e*ratio x t := by
  induction n generalizing t with
  | zero =>
    have h := OrderedRing.mul_nonneg (by grind : 0 ≤ 2*e) (ratio_bounds hx ht).1
    unfold potential gradient
    grind
  | succ n ih =>
    have h₁ := step hx hz ht he hpay
    have h₂ := ih (by grind : 0 < 2*t)
    rw [potential, potential, gradient]
    grind

theorem potential_upper {x t : R} (hx : 0 ≤ x) (ht : 0 < t) (n : Nat) :
    t * potential n x t ≤ 2*x*x := by
  induction n generalizing t with
  | zero =>
    have h := sq_nonneg x
    unfold potential
    grind
  | succ n ih =>
    have h₁ := ih (by grind : 0 < 2*t)
    have h₂ := ratio_id hx ht
    have h₃ := OrderedRing.mul_nonneg (sq_nonneg x) (ratio_bounds hx ht).1
    have h₄ := congrArg (fun y => x * y) h₂
    rw [potential]
    unfold term
    grind

theorem potential_nonneg {x t : R} (hx : 0 ≤ x) (ht : 0 < t) (n : Nat) :
    0 ≤ potential n x t := by
  induction n generalizing t with
  | zero => unfold potential; grind
  | succ n ih =>
    have h := ih (by grind : 0 < 2*t)
    have h' := OrderedRing.mul_nonneg hx (ratio_bounds hx ht).1
    rw [potential]
    unfold term
    grind

theorem potential_lower {x t : R} (hx : 0 ≤ x) (ht : 0 < t) (n : Nat)
    (h : cnt R (2^n) * t ≤ x) : cnt R n*x ≤ 2 * potential n x t := by
  induction n generalizing t with
  | zero => rw [potential,cnt_zero]; grind
  | succ n ih =>
    rw [cnt_succ]
    rw [count_pow] at h
    have ht' : 0 < 2*t := by grind
    have h₁ := ih ht' (by grind)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (count_pow_one (R := R) n) (by grind : 0 ≤ t)
    have h₃ : 1 ≤ 2*ratio x t := by
      have hid := ratio_id hx ht
      apply cancel_right _ (by grind : 0 < x+t)
      grind
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ hx
    rw [potential]
    unfold term
    grind

theorem potential_start {x : R} (hx : 0 < x) (k : Nat) : potential k x x ≤ 2*x :=
  le_mul_cancel hx (by have := potential_upper (by grind : 0 ≤ x) hx k; grind)

theorem potential_scale {x t u : R} (hx : 0 ≤ x) (ht : 0 < t) (hu : 4*u=t) (k : Nat) :
    potential k (4*x) t=4*potential k x u := by
  induction k generalizing t u with
  | zero => rw [potential,potential]; grind
  | succ k ih =>
    have h₁ := ih (by grind : 0 < 2*t) (by grind : 4*(2*u)=2*t)
    have he : ratio (4*x) t=ratio x u := by
      have h₂ := ratio_id (by grind : 0 ≤ 4*x) ht
      have h₃ := ratio_id hx (by grind : 0 < u)
      rw [← hu] at h₂ ⊢
      have hp : 0 < x+u := by grind
      have h₄ : (x+u)*ratio (4*x) (4*u)=(x+u)*ratio x u := by grind
      have h₅ := le_mul_cancel hp (a := ratio (4*x) (4*u)) (b := ratio x u) (by grind)
      have h₆ := le_mul_cancel hp (b := ratio (4*x) (4*u)) (a := ratio x u) (by grind)
      grind
    rw [potential,potential,h₁]
    unfold term
    rw [he]
    grind

def stepCost (x z : R) := ((4*z-x)*(4*z-x))/(16*x)

theorem step_pos {x : R} (hx : 0 < x) (z : R) :
    0 ≤ stepCost x z ∧ (4*z-x)*(4*z-x)=x*(16*stepCost x z) := by
  have he : stepCost x z*(16*x)=(4*z-x)*(4*z-x) := Field.div_mul_cancel (by grind)
  have hh := sq_nonneg (4*z-x)
  exact ⟨le_mul_cancel hx (by grind),by grind⟩

theorem step_bound {x z t u : R} (hx : 0 < x) (hz : 0 ≤ z) (ht : 0 < t)
    (hu : 4*u=t) (k : Nat) :
    4*potential k z u ≤
      potential k x t + gradient k x t*(4*z-x) + 32*stepCost x z := by
  obtain ⟨h₀,he⟩ := step_pos hx z
  have hx' : 0 ≤ x := by grind
  have h₁ := sum_step hx' (by grind : 0 ≤ 4*z) ht (by grind : 0 ≤ 16*stepCost x z) (by grind) k
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (ratio_bounds hx' ht).2 h₀
  rw [potential_scale hz ht hu] at h₁
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mass_four (a : Tag) (x : R) : mass (children a) (fun _ => x)=4*x := by
  simp only [children,digits,List.map_cons,List.map_nil,mass_cons,mass_nil]
  grind

def swing (h : Tag → R) (a : Tag) := mass (children a) (fun b => stepCost (h a) (h b))

theorem potential_step {h : Tag → R} {a : Tag} {t u : R}
    (hx : 0 < h a) (hn : ∀ b, 0 ≤ h b) (hs : mass (children a) h=h a)
    (ht : 0 < t) (hu : 4*u=t) (k : Nat) :
    mass (children a) (fun b => potential k (h b) u) ≤ potential k (h a) t+8*swing h a := by
  have h₁ := mass_le (children a) (fun b _ => step_bound hx (hn b) ht hu k)
  rw [mass_mul,mass_add,mass_add,mass_mul,mass_sub,mass_mul,hs,mass_four,mass_four,
    mass_mul] at h₁
  unfold swing
  grind

def Conserved (h : Tag → R) :=
  (∀ a, 0 ≤ h a) ∧ (∀ a, mass (children a) h = h a)

variable {h : Tag → R} {a : Tag}

theorem Conserved.down (hc : Conserved h) {b : Tag} (hb : b ∈ children a) : h b ≤ h a := by
  have hh := one_term (f := h) (fun x _ => hc.1 x) hb
  rw [hc.2] at hh
  exact hh

theorem swing_zero (hc : Conserved h) (hx : h a=0) : swing h a=0 := by
  unfold swing
  refine (mass_congr _ (g := fun _ => (0:R)) ?_).trans (mass_zero _)
  intro b hb
  have hh := hc.down hb
  have hs := hc.1 b
  rw [show h b=0 by grind,hx,stepCost]
  grind

theorem swing_id (hc : Conserved h) (hx : 0 < h a) :
    16*h a*swing h a =
      16*mass (children a) (fun b => h b*h b)-4*h a*h a := by
  have he (b : Tag) : (16*h a)*stepCost (h a) (h b)=
      16*(h b*h b)-(8*h a)*h b+(h a*h a) := by
    have := (step_pos hx (h b)).2
    grind
  unfold swing
  rw [← mass_mul,mass_congr _ (fun b _ => he b),mass_add,mass_sub,mass_mul,
    mass_mul,hc.2,mass_four]
  grind

theorem swing_bounds (hc : Conserved h) (a : Tag) :
    0 ≤ swing h a ∧ 4*swing h a ≤ 3*h a := by
  by_cases hx : 0 < h a
  · have h₁ := mass_le (children a)
      (fun b hb => OrderedRing.mul_le_mul_of_nonneg_left (hc.down hb) (hc.1 b))
    rw [mass_mul_right,hc.2] at h₁
    have h₂ := swing_id hc hx
    exact ⟨mass_nonneg _ (fun b _ => (step_pos hx (h b)).1),le_mul_cancel hx (by grind)⟩
  · have := hc.1 a
    rw [swing_zero hc (by grind : h a=0)]
    grind

theorem swing_full (hc : Conserved h) {b : Tag} (hx : 0 < h a) (hb : b ∈ children a)
    (he : h b=h a) : 4*swing h a=3*h a := by
  have h₁ := one_term (l := children a) (f := fun c => h c*h c)
    (fun c _ => sq_nonneg (h c)) hb
  rw [he] at h₁
  have h₂ := swing_id hc hx
  have h₃ := (swing_bounds hc a).2
  have h₄ : 3*h a ≤ 4*swing h a := le_mul_cancel hx (by grind)
  grind

noncomputable def heavy (h : Tag → R) (K : R) : Nat → Tag → R
  | 0, a => mask (K < h a) (h a)
  | n+1, a => mass (children a) (heavy h K n)

theorem heavy_le (hc : Conserved h) (K : R) (n : Nat) (a : Tag) : heavy h K n a ≤ h a := by
  induction n generalizing a with
  | zero =>
    have := hc.1 a
    rw [heavy]
    unfold mask
    split <;> grind
  | succ n ih =>
    rw [heavy]
    exact Std.IsPreorder.le_trans _ _ _ (mass_le _ (fun b _ => ih b)) (by rw [hc.2]; grind)

theorem heavy_low (hc : Conserved h) {K : R} (hx : h a ≤ K) (n : Nat) : heavy h K n a=0 := by
  induction n generalizing a with
  | zero => rw [heavy,mask_false (by grind : ¬K < h a)]
  | succ n ih =>
    rw [heavy]
    exact (mass_congr _ (g := fun _ => (0:R)) (fun b hb => ih
      (Std.IsPreorder.le_trans _ _ _ (hc.down hb) hx))).trans (mass_zero _)

/-- An internal position barrier and a budget for failed branches.
No tree needs to be chosen ahead of the observations. -/
structure Control (h : Tag → R) (K M : R) (good : Tag → Prop)
    (pot bad : Tag → R) : Prop where
  conserved : Conserved h
  threshold : 0 ≤ K
  bounds : ∀ a, good a → 0 ≤ bad a ∧ 0 ≤ pot a ∧ pot a ≤ M*h a
  step : ∀ a, good a → K < h a → bad a < h a →
    (∀ b ∈ children a, good b) ∧ mass (children a) bad ≤ bad a ∧
    pot a+swing h a ≤ mass (children a) pot

def cutoff (R : Type) [Field R] (k : Nat) := 4*cnt R (2^k)

variable {K M : R} {good : Tag → Prop} {pot bad : Tag → R}

theorem Control.walk (s : Control h K M good pot bad) (k n : Nat)
    (hc : cutoff R k ≤ K) (ha : good a)
    {t : R} (ht : 0 < t) (hend : t ≤ 4*cnt R (4^n)) :
    cnt R k*heavy h K n a ≤
      cnt R k*bad a + 2*potential k (h a) t + 16*(M*h a-pot a) := by
  induction n generalizing a t with
  | zero =>
    obtain ⟨hb,_,hp⟩ := s.bounds a ha
    have hz := OrderedRing.mul_nonneg (cnt_nonneg (R := R) k) hb
    have hi := potential_nonneg (s.conserved.1 a) ht k
    rw [heavy]
    by_cases hh : K < h a
    · rw [mask_true hh]
      rw [Nat.pow_zero,cnt_succ,cnt_zero] at hend
      have hu := OrderedRing.mul_le_mul_of_nonneg_left
        (by grind : t ≤ 4) (cnt_nonneg (R := R) (2^k))
      unfold cutoff at hc
      have h₁ := potential_lower (s.conserved.1 a) ht k (by grind)
      grind
    · rw [mask_false hh]
      grind
  | succ n ih =>
    obtain ⟨hb,_,hp⟩ := s.bounds a ha
    have hz := OrderedRing.mul_nonneg (cnt_nonneg (R := R) k) hb
    have hi := potential_nonneg (s.conserved.1 a) ht k
    by_cases hh : K < h a
    · by_cases hf : bad a < h a
      · obtain ⟨hs,hb',hp'⟩ := s.step a ha hh hf
        have hu : t/4*4=t := Field.div_mul_cancel (by grind)
        have hu' : 0 < t/4 := by grind
        have he : t/4 ≤ 4*cnt R (4^n) := by
          rw [Nat.pow_succ,cnt_mul] at hend
          have h₀ : cnt R 4=4 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero];grind
          rw [h₀] at hend
          grind
        have hsum := mass_le (children a) (fun b h => ih (hs b h) hu' he)
        rw [mass_mul,mass_add,mass_add,mass_mul,mass_mul,mass_mul,mass_sub,mass_mul,
          s.conserved.2] at hsum
        have hpos : 0 < h a := by have := s.threshold; grind
        have h₁ := potential_step hpos s.conserved.1 (s.conserved.2 a) ht
          (by grind : 4*(t/4)=t) k
        have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hb' (cnt_nonneg (R := R) k)
        rw [heavy]
        grind
      · have h₁ := heavy_le s.conserved K (n+1) a
        have h₂ := OrderedRing.mul_le_mul_of_nonneg_left
          (by grind : heavy h K (n+1) a ≤ bad a) (cnt_nonneg (R := R) k)
        grind
    · rw [heavy_low s.conserved (by grind : h a ≤ K)]
      grind

theorem Control.root (s : Control h K M good pot bad) (k n : Nat)
    (hc : cutoff R k ≤ K) (ha : good a) (ht : 0 < h a) (hend : h a ≤ 4*cnt R (4^n)) :
    cnt R k*heavy h K n a ≤ cnt R k*bad a+(4+16*M)*h a := by
  have h₁ := s.walk k n hc ha ht hend
  have h₂ := potential_start ht k
  have h₃ := (s.bounds a ha).2.1
  grind

theorem Control.small (s : Control h K M good pot bad) (k n q : Nat)
    (hc : cutoff R k ≤ K) (ha : good a) (ht : 0 < h a) (hend : h a ≤ 4*cnt R (4^n))
    (hk : 0 < k) (hs : 2*cnt R q*(4+16*M) ≤ cnt R k) (hl : 2*cnt R q*bad a ≤ h a) :
    cnt R q*heavy h K n a ≤ h a := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (s.root k n hc ha ht hend)
    (cnt_nonneg (R := R) q)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hl (cnt_nonneg (R := R) k)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hs (s.conserved.1 a)
  apply le_mul_cancel (cnt_pos (R := R) hk)
  grind

end CapBarrier101

#print axioms CapBarrier101.potential_start
#print axioms CapBarrier101.potential_lower
#print axioms CapBarrier101.potential_scale
#print axioms CapBarrier101.potential_step
#print axioms CapBarrier101.swing_bounds
#print axioms CapBarrier101.swing_full
#print axioms CapBarrier101.heavy_le
#print axioms CapBarrier101.heavy_low
#print axioms CapBarrier101.Control.walk
#print axioms CapBarrier101.Control.root
#print axioms CapBarrier101.Control.small
