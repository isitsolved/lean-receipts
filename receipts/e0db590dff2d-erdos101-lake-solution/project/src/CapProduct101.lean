import CapUI101

/-!
# Exact line products before position restriction

For all the six role pairs, the list of atoms in a half-open tile is
obtained by restricting the full Cartesian product of the corresponding
two original role lists. Normalizing the tile changes only the offset of
each carrier. All of its partners use that same offset and the same ID.
-/
namespace CapProduct101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101

variable {V R : Type}

theorem choose_and (l : List V) (P Q : V → Prop) :
    choose (choose l P) Q=choose l (fun x => P x ∧ Q x) := by
  classical
  unfold choose
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp
  grind

theorem choose_iff (l : List V) {P Q : V → Prop} (h : ∀ a ∈ l, P a ↔ Q a) :
    choose l P=choose l Q := by
  classical
  unfold choose
  apply List.filter_congr
  intro a ha
  simp [h a ha]

theorem choose_cart (s t : List V) (P Q : V → Prop) :
    choose (cart s t) (fun p => P p.1 ∧ Q p.2)=cart (choose s P) (choose t Q) := by
  classical
  induction t with
  | nil => simp [choose,cart]
  | cons a t ih =>
    change choose (s.map (fun x => (x,a)) ++ cart s t) _=_
    unfold choose at *
    rw [List.filter_append,ih,List.filter_map]
    by_cases h : Q a
    · simp [cart,h,Function.comp_def]
    · simp [cart,h,Function.comp_def]

variable [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {η : R} {z : Quad R} {X Y : V → R} {i j : Role} {u : R×R} {T : Tile R}

noncomputable def lines (s : List V) (η : R) (z : Quad R) (X : V → R) (i : Role) :=
  choose s (Band η z X i)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem products (s : List V) (η : R) (z : Quad R) (X Y : V → R) (B : R×R → Prop)
    (hb : Before i j) :
    pairs s η z X Y B i j =
    choose (cart (lines s η z X i) (lines s η z X j)) (fun p => B (point X Y p)) := by
  unfold pairs inRegion atoms lines
  rw [← choose_cart,choose_and,choose_and,choose_and]
  apply choose_iff
  intro p _
  constructor
  · intro h
    exact ⟨h.2.2,h.2.1⟩
  · intro h
    exact ⟨⟨i,j,hb,h.1⟩,h.2,h.1⟩

def unit (R : Type) [Field R] : Tile R := ⟨(0,0),1⟩
def norm (T : Tile R) (u : R×R) := ((u.1-T.lo.1)/T.side,(u.2-T.lo.2)/T.side)
def moved (T : Tile R) (X Y : V → R) (v : V) := (Y v-T.lo.1*X v-T.lo.2)/T.side

theorem norm_id (ht : 0 < T.side) (u : R×R) :
    (norm T u).1*T.side=u.1-T.lo.1 ∧ (norm T u).2*T.side=u.2-T.lo.2 :=
  ⟨Field.div_mul_cancel (by grind),Field.div_mul_cancel (by grind)⟩

theorem moved_touch (X Y : V → R) (v : V) (ht : 0 < T.side) (u : R×R) :
    Touch X (moved T X Y) (norm T u) v ↔ Touch X Y u v := by
  obtain ⟨h₁,h₂⟩ := norm_id ht u
  have h₃ : moved T X Y v*T.side=Y v-T.lo.1*X v-T.lo.2 :=
    Field.div_mul_cancel (by grind)
  unfold Touch
  constructor
  · intro h
    rw [h] at h₃
    grind
  · intro h
    have he : moved T X Y v*T.side=((norm T u).1*X v+(norm T u).2)*T.side := by grind
    have h₄ := Field.mul_inv_cancel (by grind : T.side ≠ 0)
    have := congrArg (fun x => x*T.side⁻¹) he
    grind

theorem moved_cross (ht : 0 < T.side) (X Y : V → R) (p : V×V) (hx : X p.1 ≠ X p.2) :
    point X (moved T X Y) p=norm T (point X Y p) := by
  obtain ⟨ha,hb⟩ := point_hits (Y := Y) hx
  exact point_unique hx ((moved_touch X Y p.1 ht _).mpr ha) ((moved_touch X Y p.2 ht _).mpr hb)

theorem norm_coordinate {r t x : R} (ht : 0 < t) :
    (0 ≤ (x-r)/t ∧ (x-r)/t < 1) ↔ (r ≤ x ∧ x < r+t) := by
  have he := Field.div_mul_cancel (x := x-r) (by grind : t ≠ 0)
  constructor
  · intro h
    have h₁ := OrderedRing.mul_nonneg h.1 (by grind : 0 ≤ t)
    have h₂ := OrderedRing.mul_pos (by grind : 0 < 1-(x-r)/t) ht
    grind
  · intro h
    have h₁ : 0 ≤ (x-r)/t := le_mul_cancel ht (by grind)
    refine ⟨h₁,?_⟩
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : 1 ≤ (x-r)/t) (by grind : 0 ≤ t)
    grind

theorem norm_half (ht : 0 < T.side) (u : R×R) :
    Half (unit R) (norm T u) ↔ Half T u := by
  unfold Half unit norm
  simp only
  have h₀ : (0:R)+1=1 := by grind
  rw [h₀,norm_coordinate ht,norm_coordinate ht]

theorem actual_products (s : List V) (X Y : V → R) (ht : 0 < T.side)
    (ha : Apart η z) (hη : 0 < η) (hb : Before i j) :
    pairs s η z X Y (Half T) i j =
      choose (cart (lines s η z X i) (lines s η z X j))
        (fun p => Half (unit R) (point X (moved T X Y) p)) := by
  rw [products s η z X Y (Half T) hb]
  apply choose_iff
  intro p hp
  obtain ⟨y,hy,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  have hc : Cross η z X (x,y) :=
    ⟨i,j,hb,((mem_choose _ _).mp hx).2,((mem_choose _ _).mp hy).2⟩
  rw [moved_cross ht X Y _ (slope_ne ha hη hc),norm_half ht]

theorem norm_deep (ht : 0 < T.side) (hu : Deep T u) :
    Deep (unit R) (norm T u) := by
  obtain ⟨h₁,h₂⟩ := norm_id ht u
  unfold Deep at *
  unfold unit
  simp only
  constructor <;> constructor <;> apply le_mul_cancel ht <;> grind

theorem norm_gap (ht : 0 < T.side) (u v : R×R) :
    dist (norm T u) (norm T v)*T.side=dist u v := by
  have hx := norm_id ht u
  have hy := norm_id ht v
  have h₁ : square (dist u v) u v := (dist_le _ _ _).mp (by grind)
  let d := dist (norm T u) (norm T v)
  have h₂ : square d (norm T u) (norm T v) := (dist_le _ _ _).mp (by unfold d; grind)
  have h₃ : dist u v ≤ d*T.side := by
    apply (dist_le _ _ _).mpr
    unfold square Box at h₂ ⊢
    have ht' : 0 ≤ T.side := by grind
    have ha := OrderedRing.mul_le_mul_of_nonneg_right h₂.1.1 ht'
    have hb := OrderedRing.mul_le_mul_of_nonneg_right h₂.1.2 ht'
    have hc := OrderedRing.mul_le_mul_of_nonneg_right h₂.2.1 ht'
    have hd := OrderedRing.mul_le_mul_of_nonneg_right h₂.2.2 ht'
    grind
  have h₄ : d ≤ dist u v/T.side := by
    apply (dist_le _ _ _).mpr
    have he := Field.div_mul_cancel (x := dist u v) (by grind : T.side ≠ 0)
    unfold square Box at h₁ ⊢
    constructor <;> constructor <;> apply le_mul_cancel ht <;> grind
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₄ (by grind : 0 ≤ T.side)
  rw [Field.div_mul_cancel (by grind : T.side ≠ 0)] at h₅
  change d*T.side=dist u v
  grind

variable {I : Type} {A J : R} {w : I → R×R} {P : Packet V I R} {a : Tag}

theorem core_geometry (hJ : 0 < J) (hp : Placed w A J P a)
    {e f : I} (he : e ∈ P.inner) (hf : f ∈ P.outer) :
    let u := norm (tile J 0 a) (w e)
    let v := norm (tile J 0 a) (w f)
    Deep (unit R) u ∧ Deep (unit R) v ∧ 1 ≤ 8*A*dist u v := by
  have hs := tile_pos hJ 0 a
  refine ⟨norm_deep hs (hp.inner e he),norm_deep hs (hp.outer f hf),?_⟩
  apply le_mul_cancel hs
  have h₁ := hp.gap e he f hf
  have h₂ := norm_gap hs (w e) (w f)
  rw [← h₂] at h₁
  grind

variable {s : List V} {l : List I} {q : I → Quad V}

theorem product_mean (fr : Frame s l q X Y w η z) (ht : 0 < T.side)
    (hb : Before i j) (f : (R×R) → R → R → R) :
    mean (inRegion s η z X Y (Half T)) (fun p =>
      observable η z X (i,j) (f (norm T (point X Y p))) p) =
    mass (choose (cart (lines s η z X i) (lines s η z X j))
      (fun p => Half (unit R) (point X (moved T X Y) p)))
      (fun p => f (point X (moved T X Y) p) (X p.1) (X p.2)) /
      cnt R (inRegion s η z X Y (Half T)).length := by
  rw [← actual_products s X Y ht fr.apart fr.width hb]
  unfold mean observable
  simp only
  have he : mass (inRegion s η z X Y (Half T)) (fun p =>
      mask (Family η z X i j p) (f (norm T (point X Y p)) (X p.1) (X p.2))) =
      mass (pairs s η z X Y (Half T) i j)
        (fun p => f (norm T (point X Y p)) (X p.1) (X p.2)) := by
    rw [pairs,mass_choose]
  rw [he]
  congr 1
  apply mass_congr
  intro p hp
  have h₁ := ((mem_choose _ _).mp hp).1
  have h₂ := ((mem_choose _ _).mp h₁).1
  have h₃ := (atoms_mem.mp h₂).2.2
  rw [moved_cross ht X Y _ (slope_ne fr.apart fr.width h₃)]

end CapProduct101

#print axioms CapProduct101.products
#print axioms CapProduct101.moved_touch
#print axioms CapProduct101.moved_cross
#print axioms CapProduct101.norm_half
#print axioms CapProduct101.actual_products
#print axioms CapProduct101.norm_deep
#print axioms CapProduct101.norm_gap
#print axioms CapProduct101.core_geometry
#print axioms CapProduct101.product_mean
