import CapContract101

/-!
# Actual local offset products in the normalized square

No restriction survives inside the offset tubes. The same original
line sum on the same carrier IDs serves each of its partners. The
comparison is quantitative in the actual empirical angular future.
-/
namespace CapSlice101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapStrip101 CapProduct101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m₀ : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a root : Tag} {i j : Role} {B : R} {L G : Tag → R}

def proj (t : R) (u : R×R) := u.1*t+u.2

def Inside (δ : R) (c : R×R) :=
  0 < δ ∧ δ ≤ c.1 ∧ c.1+δ ≤ 1 ∧ δ ≤ c.2 ∧ c.2+δ ≤ 1

def Tube (η δ : R) (c : R×R) (f : R → R → R) :=
  ∀ t y, Box 1 t → f t y ≠ 0 → Box (η*δ) (y-proj t c)

variable {u c : R×R} {x y : R} {f g : R → R → R}

theorem close {t w : R} (hη : 0 < η) (hd : 0 < δ)
    (hx : ¬Box (4*η) t) (hy : Box (2*(η*δ)) (w*t)) :
    -δ < w ∧ w < δ := by
  unfold Box at hx hy
  have := OrderedRing.mul_pos hη hd
  constructor
  · apply Classical.byContradiction
    intro hn
    by_cases ht : 4*η ≤ t
    · have := mul_le (by grind : 0 ≤ δ) (by grind : 0 ≤ 4*η)
        (by grind : δ ≤ -w) ht
      grind
    · have := mul_le (by grind : 0 ≤ δ) (by grind : 0 ≤ 4*η)
        (by grind : δ ≤ -w) (by grind : 4*η ≤ -t)
      grind
  · apply Classical.byContradiction
    intro hn
    by_cases ht : 4*η ≤ t
    · have := mul_le (by grind : 0 ≤ δ) (by grind : 0 ≤ 4*η)
        (by grind : δ ≤ w) ht
      grind
    · have := mul_le (by grind : 0 ≤ δ) (by grind : 0 ≤ 4*η)
        (by grind : δ ≤ w) (by grind : 4*η ≤ -t)
      grind

theorem tube_half (hη : 0 < η) (hc : Inside δ c)
    (hx : Box 1 x) (hy : Box 1 y) (hgap : ¬Box (4*η) (x-y))
    (hf : Tube η δ c f) (hg : Tube η δ c g)
    (h₁ : f x (proj x u) ≠ 0) (h₂ : g y (proj y u) ≠ 0) :
    Half (unit R) u := by
  have h₃ := hf x (proj x u) hx h₁
  have h₄ := hg y (proj y u) hy h₂
  have h₅ := box_mul hx h₄
  have h₆ := box_mul hy h₃
  have hm : -δ < u.1-c.1 ∧ u.1-c.1 < δ := close hη hc.1 hgap (by
    unfold Box proj at h₃ h₄
    unfold Box
    grind)
  have hb : -δ < u.2-c.2 ∧ u.2-c.2 < δ := close hη hc.1 hgap (by
    unfold Box proj at h₅ h₆
    unfold Box
    grind)
  unfold Inside at hc
  unfold Half unit
  simp only
  grind

def kernel (f g : R → R → R) (T : Tile R) (u : R×R) (x y : R) :=
  f x (proj x (norm T u))*g y (proj y (norm T u))

noncomputable def weightedLines (v : View V I R η A D d m₀) (i : Role)
    (Y : V → R) (f : R → R → R) :=
  mass (lines v.input.s η v.z v.X i) (fun z => f (v.X z) (Y z))

theorem uncrop (v : View V I R η A D d m₀) (Y : V → R)
    (hb : Before i j) (hc : Inside δ c) (hf : Tube η δ c f) (hg : Tube η δ c g) :
    mass (choose (cart (lines v.input.s η v.z v.X i) (lines v.input.s η v.z v.X j))
        (fun e => Half (unit R) (point v.X Y e)))
      (fun e => f (v.X e.1) (proj (v.X e.1) (point v.X Y e))*
        g (v.X e.2) (proj (v.X e.2) (point v.X Y e))) =
    weightedLines v i Y f * weightedLines v j Y g := by
  rw [mass_choose,mass_cart,weightedLines,weightedLines,← mass_mul]
  apply mass_congr
  intro b hh
  rw [← mass_mul_right]
  apply mass_congr
  intro a hh'
  have ha : Band η v.z v.X i a := ((mem_choose _ _).mp hh').2
  have hv : Band η v.z v.X j b := ((mem_choose _ _).mp hh).2
  have hsep := band_sep v.frame.apart v.frame.width ha hv (distinct hb)
  have hne := slope_ne v.frame.apart v.frame.width
    (p := (a,b)) ⟨i,j,hb,ha,hv⟩
  obtain ⟨h₁,h₂⟩ := point_hits (Y := Y) (p := (a,b)) hne
  let u := point v.X Y (a,b)
  change Y a=proj (v.X a) u at h₁
  change Y b=proj (v.X b) u at h₂
  change mask (Half (unit R) u) (f (v.X a) (proj (v.X a) u)*g (v.X b) (proj (v.X b) u))=
    f (v.X a) (Y a)*g (v.X b) (Y b)
  rw [h₁,h₂]
  by_cases h : Half (unit R) u
  · exact mask_true h _
  rw [mask_false h]
  by_cases h₃ : f (v.X a) (proj (v.X a) u)=0
  · rw [h₃]; grind
  by_cases h₄ : g (v.X b) (proj (v.X b) u)=0
  · rw [h₄]; grind
  exact False.elim (h (tube_half v.frame.width hc ha.1 hv.1 hsep hf hg h₃ h₄))

noncomputable def total (p : Prepared v) (a : Tag) (i : Role) (f : R → R → R) :=
  weightedLines v i (moved (tile p.J 0 a) v.X v.Y) f

theorem actual (p : Prepared v) (a : Tag) (hb : Before i j) (hc : Inside δ c)
    (hf : Tube η δ c f) (hg : Tube η δ c g) (hh : 0 < counts p a) :
    mass (tileAtoms p a) (fun u => reading v (i,j) (kernel f g (tile p.J 0 a)) u u) =
    total p a i f * total p a j g := by
  let T := tile p.J 0 a
  have he := product_mean v.frame (tile_pos p.gauge.pos 0 a) hb
    (fun z t s => f t (proj t z)*g s (proj s z))
  rw [uncrop v _ hb hc hf hg] at he
  rw [← expand_mean]
  change counts p a * mean (tileAtoms p a) (fun u => reading v (i,j) (kernel f g T) u u)=_
  have he' : mean (tileAtoms p a) (fun u => reading v (i,j) (kernel f g T) u u)=
      total p a i f * total p a j g / counts p a := he
  rw [he']
  have := Field.div_mul_cancel (x := total p a i f * total p a j g)
    (by grind : counts p a ≠ 0)
  grind

noncomputable def baseline (p : Prepared v) (a : Tag) (i j : Role) (f g : R → R → R) :=
  mass (pairs v.input.s η v.z v.X v.Y (Half (tile p.J 0 a)) i j)
    (fun v' => mean (tileAtoms p a) (fun u =>
      kernel f g (tile p.J 0 a) (v.pt u) (v.X v'.1) (v.X v'.2)))

theorem baseline_id (p : Prepared v) (a : Tag) (i j : Role) (f g : R → R → R) :
    mass (tileAtoms p a) (fun u => mean (tileAtoms p a)
      (reading v (i,j) (kernel f g (tile p.J 0 a)) u)) = baseline p a i j f g := by
  unfold baseline pairs mean reading observable
  simp only [Field.div_eq_mul_inv]
  rw [mass_mul_right,swap_mass,mass_choose,← mass_mul_right]
  apply mass_congr
  intro t _
  by_cases h : Family η v.z v.X i j t
  · simp only [mask_true h]
  · simp only [mask_false h,mass_zero]
    grind

theorem slice (ha : Accumulates R)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (hb : Before i j) (hc : Inside δ c)
    (hf : Tube η δ c f) (hg : Tube η δ c g) (hh : 0 < counts p a)
    (hB : 0 ≤ B) (hK : Smooth p a B (kernel f g (tile p.J 0 a))) :
    let err := total p a i f * total p a j g - baseline p a i j f g
    err*err ≤ 18*size p B a*size p B a*counts p a*G a := by
  have h₁ := angular_bound ha hs hb hB hK
  unfold covariance at h₁
  rw [actual p a hb hc hf hg hh,baseline_id] at h₁
  exact h₁

end CapSlice101

#print axioms CapSlice101.tube_half
#print axioms CapSlice101.uncrop
#print axioms CapSlice101.actual
#print axioms CapSlice101.baseline_id
#print axioms CapSlice101.slice
