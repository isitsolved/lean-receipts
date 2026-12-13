import CapMesh101

/-!
# Local rigidity from tensor hats

For two translation-invariant responses on all small tensor tents, their
cross-product identity extends to every compactly supported Lipschitz
test on the smaller square. The result uses a single dyadic grid, no
Lebesgue differentiation and no signed-measure compactness.
-/
namespace CapLocal101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

open CapHats101 CapMesh101
variable {f g : R → R → R} {D I : (R → R → R) → R} {C K r a h : R}

structure Regular (r C : R) (f : R → R → R) : Prop where
  pos : 0≤C
  x : ∀ y, Off (-r) r (fun x => f x y)
  y : ∀ x, Off (-r) r (f x)
  dx : ∀ y, Step C (fun x => f x y)
  dy : ∀ x, Step C (f x)

def tr (f : R → R → R) := fun x y => f y x

def row (r : R) (n : Nat) (f : R → R → R) :=
  fun x y => draw (-r) (width r n) (count n) (fun a => f a y) x

def interp (r : R) (f : R → R → R) (n : Nat) :=
  row r n (tr (row r n (tr f)))

theorem regular (hr : 0<r) (hf : Lip C f) (hs : Local (r/2) f) : Regular r C f := by
  have := halve r
  refine ⟨hf.1,?_,?_,?_,?_⟩
  · intro y x hx
    apply Classical.byContradiction
    intro hn
    have := hs x y hn
    unfold Box at *
    grind
  · intro x y hy
    apply Classical.byContradiction
    intro hn
    have := hs x y hn
    unfold Box at *
    grind
  · intro y x u hxu
    exact hf.2 x y u y _ (by unfold Box;grind) (by unfold Box;grind)
  · intro x y v hyv
    exact hf.2 x y x v _ (by unfold Box;grind) (by unfold Box;grind)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Regular.swap (hf : Regular r C f) : Regular r C (tr f) :=
  ⟨hf.pos,hf.y,hf.x,hf.dy,hf.dx⟩

theorem Regular.lip (hf : Regular r C f) : Lip (2*C) f := by
  refine ⟨by have := hf.pos;grind,?_⟩
  intro x y u v b hb hb'
  have := (hf.dx y).lip hf.pos hb
  have := (hf.dy u).lip hf.pos hb'
  unfold Box at *
  grind

theorem Regular.support (hf : Regular r C f) : Local r f := by
  intro x y hn
  have hx : ¬(x≤-r ∨ r≤x) := fun h => hn (hf.x y _ h)
  have hy : ¬(y≤-r ∨ r≤y) := fun h => hn (hf.y x _ h)
  unfold Box
  grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem draw_zero (a h : R) (k : Nat) {u : R → R} (hu : ∀ x, u x=0) (x : R) :
    draw a h k u x=0 := by
  induction k generalizing a with
  | zero => rw [draw,hu];grind
  | succ k ih => rw [draw,hu,ih];grind

theorem Regular.nodes (hf : Regular r C f) (n : Nat) (y : R) :
    Off (-r) (stop (-r) (width r n) (count n)) (fun x => f x y) := by
  rw [mesh_stop]
  exact hf.x y

theorem Regular.row_ok (hf : Regular r C f) (hr : 0<r) (n : Nat) : Regular r C (row r n f) := by
  have hh := width_pos hr n
  refine ⟨hf.pos,?_,?_,?_,?_⟩
  · intro y
    have hx := draw_off hh (hf.nodes n y)
    rw [mesh_stop] at hx
    exact hx
  · intro x y hy
    exact draw_zero _ _ _ (u:=fun a => f a y) (fun a => hf.y a y hy) x
  · exact fun y => draw_step hh (hf.nodes n y) hf.pos (hf.dx y)
  · intro x y v hyv
    exact stay hh (count_pos n) (hf.nodes n y) (hf.nodes n v)
      (OrderedRing.mul_nonneg hf.pos (by grind : 0≤v-y)) (fun a => hf.dy a y v hyv) x

theorem Regular.row_error (hf : Regular r C f) (hr : 0<r) (n : Nat) (x y : R) :
    Box (C*width r n) (row r n f x y - f x y) :=
  approx (width_pos hr n) (count_pos n) (hf.nodes n y) hf.pos (hf.dx y) x

theorem Regular.interp_ok (hf : Regular r C f) (hr : 0<r) (n : Nat) :
    Regular r C (interp r f n) :=
  (hf.swap.row_ok hr n).swap.row_ok hr n

theorem Regular.interp_error (hf : Regular r C f) (hr : 0<r) (n : Nat) (x y : R) :
    Box (2*C*width r n) (interp r f n x y - f x y) := by
  have h₁ := hf.swap.row_error hr n y x
  have h₂ := (hf.swap.row_ok hr n).swap.row_error hr n x y
  unfold interp tr
  unfold tr at h₁ h₂
  unfold Box at *
  grind

theorem Regular.uniform (hf : Regular r C f) (hr : 0<r) (ha : Accumulates R) :
    Uniformly (interp r f) f := by
  intro ε hε
  obtain ⟨δ,hδ,_,hd⟩ := arbitrarily_small (by grind : (0:R)<1) ε hε (2*C)
  obtain ⟨k,hk⟩ := shrink (s:=r) ha hδ
  refine ⟨k,?_⟩
  intro n hn x y
  have h₁ := width_antitone hr hn
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (by grind : width r n≤δ)
    (by have := hf.pos;grind : 0≤2*C)
  have h₃ := hf.interp_error hr n x y
  unfold Box at *
  grind

def Agrees (r : R) (D I : (R → R → R) → R) (f : R → R → R) :=
  (∃ C, Lip C f) ∧ D f*I (xy 0 r 0 r)=I f*D (xy 0 r 0 r)

theorem Agrees.add (hf : Agrees r D I f) (hg : Agrees r D I g)
    (hd : Algebra D) (hi : Algebra I) :
    Agrees r D I (fun x y => f x y+g x y) := by
  obtain ⟨⟨C,hc⟩,he⟩ := hf
  obtain ⟨⟨E,hg⟩,he'⟩ := hg
  refine ⟨⟨_,hc.add hg⟩,?_⟩
  rw [hd.add hc hg,hi.add hc hg]
  grind

theorem Agrees.scale (hf : Agrees r D I f) (hd : Algebra D) (hi : Algebra I) (t : R) :
    Agrees r D I (fun x y => t*f x y) := by
  obtain ⟨⟨C,hc⟩,he⟩ := hf
  refine ⟨⟨_,hc.scale t⟩,?_⟩
  rw [hd.scale hc t,hi.scale hc t]
  grind

theorem column_agrees (hd : Algebra D) (hi : Algebra I)
    {u : R → R} {b : R} {k : Nat} (hh : 0<h)
    (ha : -r≤b) (hb : stop b h k≤r)
    (hp : ∀ s, Box r s → Agrees r D I (xy a h s h)) :
    Agrees r D I (fun x y => tent a h x * draw b h k u y) := by
  induction k generalizing b with
  | zero =>
    rw [stop_zero] at hb
    have he : (fun x y => tent a h x * draw b h 0 u y) =
        fun x y => (h⁻¹*u b)*xy a h b h x y := by
      funext x y
      rw [draw]
      unfold xy
      grind
    rw [he]
    exact (hp b ⟨ha,hb⟩).scale hd hi _
  | succ k ih =>
    rw [stop_succ] at hb
    have := stop_le hh (b+h) k
    have he : (fun x y => tent a h x * draw b h (k+1) u y) =
        fun x y => (h⁻¹*u b)*xy a h b h x y + tent a h x * draw (b+h) h k u y := by
      funext x y
      rw [draw]
      unfold xy
      grind
    rw [he]
    exact ((hp b ⟨ha,by grind⟩).scale hd hi _).add (ih (by grind) hb) hd hi

theorem row_agrees (hd : Algebra D) (hi : Algebra I)
    {u : R → R → R} {k : Nat} (hh : 0<h)
    (ha : -r≤a) (hb : stop a h k≤r)
    (hp : ∀ s, Box r s → Agrees r D I (fun x y => tent s h x * u s y)) :
    Agrees r D I (fun x y => draw a h k (fun z => u z y) x) := by
  induction k generalizing a with
  | zero =>
    rw [stop_zero] at hb
    exact (hp a ⟨ha,hb⟩).scale hd hi h⁻¹
  | succ k ih =>
    rw [stop_succ] at hb
    have := stop_le hh (a+h) k
    exact ((hp a ⟨ha,by grind⟩).scale hd hi h⁻¹).add
      (ih (by grind) hb) hd hi

theorem interp_agrees (hr : 0<r) (hd : Algebra D) (ht : Independent r D)
    (hi : Algebra I) (hu : Independent r I) (f : R → R → R) (n : Nat) :
    Agrees r D I (interp r f n) := by
  have hh := width_pos hr n
  have hs : stop (-r) (width r n) (count n)≤r := by rw [mesh_stop];grind
  unfold interp row tr
  apply row_agrees hd hi (u:=fun s y =>
    draw (-r) (width r n) (count n) (f s) y) hh (by grind) hs
  intro a ha
  apply column_agrees hd hi hh (by grind) hs
  intro s hb
  exact ⟨⟨_,lip_xy (by grind : 0≤width r n) (by grind) _ _⟩,dyadic hr hd ht hi hu n ha hb⟩

theorem area (ha : Accumulates R) (hr : 0<r)
    (hd : Algebra D) (ht : Independent r D) (hs : Stable r D)
    (hi : Algebra I) (hu : Independent r I) (hi' : Stable r I)
    (hf : Lip C f) (hl : Local (r/2) f) :
    D f*I (xy 0 r 0 r)=I f*D (xy 0 r 0 r) := by
  have h := regular hr hf hl
  have h₁ := h.uniform hr ha
  have h₂ := fun n => (h.interp_ok hr n).lip
  have h₃ := fun n => (h.interp_ok hr n).support
  have h₄ := (hs h.lip h.support h₂ h₃ h₁).mul (tend_const (I (xy 0 r 0 r)))
  have h₅ := (hi' h.lip h.support h₂ h₃ h₁).mul (tend_const (D (xy 0 r 0 r)))
  apply Tends.unique _ h₅
  exact h₄.congr (fun n => (interp_agrees hr hd ht hi hu f n).2)

theorem proportional (ha : Accumulates R) (hr : 0<r)
    (hd : Algebra D) (ht : Independent r D) (hs : Stable r D)
    (hi : Algebra I) (hu : Independent r I) (hi' : Stable r I)
    (hn : I (xy 0 r 0 r)≠0) :
    ∃ c : R, ∀ {C f}, Lip C f → Local (r/2) f → D f=c*I f := by
  refine ⟨D (xy 0 r 0 r)*(I (xy 0 r 0 r))⁻¹,?_⟩
  intro C f hf hl
  have he := area ha hr hd ht hs hi hu hi' hf hl
  have := Field.mul_inv_cancel hn
  grind

end
end CapLocal101

#print axioms CapLocal101.area
#print axioms CapLocal101.proportional
