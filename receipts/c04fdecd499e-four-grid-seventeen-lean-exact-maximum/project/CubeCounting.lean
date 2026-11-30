import CubeGeometry

namespace CubeGrid

def parity : (d : ℕ) → Point d → Point d
  | 0, _ => ()
  | d+1, x => (x.1%2, parity d x.2)

def opposite : (d : ℕ) → Point d → Point d
  | 0, _ => ()
  | d+1, p => (1-p.1, opposite d p.2)

def unitCorner : (d : ℕ) → Point d → Point d → Point d
  | 0, _, _ => ()
  | d+1, a, p => (if a.1%2 = p.1 then a.1 else a.1+1, unitCorner d a.2 p.2)

def coordMin : (d : ℕ) → Point d → Point d → Point d
  | 0, _, _ => ()
  | d+1, x,y => (min x.1 y.1, coordMin d x.2 y.2)

def nearOuter : (d : ℕ) → Point d → Point d
  | 0, _ => ()
  | d+1, x => (if x.1 < 2 then 0 else 3, nearOuter d x.2)

def origin : (d : ℕ) → Point d
  | 0 => ()
  | d+1 => (0,origin d)

theorem parity_mem (d : ℕ) (x : Point d) : parity d x ∈ box d 2 := by
  induction d with
  | zero => simp [box,parity]
  | succ d ih => exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ih x.2⟩

/- These small geometric identities involve a single cube at a time. -/
set_option maxHeartbeats 0 in
theorem opposite_ok : ∀ p ∈ box 4 2,
    opposite 4 p ∈ box 4 2 ∧ opposite 4 (opposite 4 p) = p := by decide +kernel

set_option maxHeartbeats 0 in
theorem full_geometry : ∀ p ∈ box 4 2,
    (vertices 4 2 p).card = 16 ∧ ∀ x ∈ vertices 4 2 p, parity 4 x = p := by decide +kernel

set_option maxHeartbeats 0 in
theorem corner_geometry : ∀ p ∈ box 4 2, ∀ a ∈ box 4 3,
    unitCorner 4 a p ∈ vertices 4 1 a ∧ parity 4 (unitCorner 4 a p) = p ∧
    coordMin 4 (unitCorner 4 a p) (unitCorner 4 a (opposite 4 p)) = a := by decide +kernel

theorem outer_contains (d : ℕ) (x : Point d) : nearOuter d x ∈ vertices d 3 (origin d) := by
  induction d with
  | zero => simp [nearOuter,vertices]
  | succ d ih =>
    apply Finset.mem_product.mpr
    exact ⟨by change (if x.1 < 2 then 0 else 3) ∈ ({0,0+3} : Finset ℕ); split <;> simp, ih x.2⟩

theorem unit_near_outer (d : ℕ) {x a : Point d} (hx : x ∈ box d 4) (ha : a ∈ box d 3)
    (h : nearOuter d x ∈ vertices d 1 a) : x ∈ vertices d 1 a := by
  induction d with
  | zero => cases x; simp [vertices]
  | succ d ih =>
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨ha1,ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hc,hr⟩ := Finset.mem_product.mp h
    apply Finset.mem_product.mpr
    refine ⟨?_,ih hx2 ha2 hr⟩
    have ux := Finset.mem_range.mp hx1
    have ua := Finset.mem_range.mp ha1
    change (if x.1 < 2 then 0 else 3) ∈ ({a.1,a.1+1} : Finset ℕ) at hc
    change x.1 ∈ ({a.1,a.1+1} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    split at hc <;> omega

def fiber (S : Finset (Point 4)) (p : Point 4) := S.filter (fun x => parity 4 x = p)
def occupancy (S : Finset (Point 4)) (p : Point 4) := (fiber S p).card
def full (S : Finset (Point 4)) (p : Point 4) : ℕ := if p ∈ anchors S 2 then 1 else 0

theorem sum_occupancy (S : Finset (Point 4)) :
    ∑ p ∈ box 4 2, occupancy S p = S.card := by
  exact (Finset.card_eq_sum_card_fiberwise (f := parity 4) (fun x _ => parity_mem 4 x)).symm

theorem sum_full (S : Finset (Point 4)) : ∑ p ∈ box 4 2, full S p = (anchors S 2).card := by
  have hs : anchors S 2 ⊆ box 4 2 := Finset.filter_subset _ _
  have he : (box 4 2).filter (fun p => p ∈ anchors S 2) = anchors S 2 := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
  change (∑ p ∈ box 4 2, if p ∈ anchors S 2 then (1:ℕ) else 0) = _
  rw [Finset.sum_boole,he]
  rfl

theorem sum_opp (f : Point 4 → ℕ) :
    ∑ p ∈ box 4 2, f (opposite 4 p) = ∑ p ∈ box 4 2, f p :=
  Finset.sum_nbij' (opposite 4) (opposite 4) (fun p hp => (opposite_ok p hp).1)
    (fun p hp => (opposite_ok p hp).1) (fun p hp => (opposite_ok p hp).2)
    (fun p hp => (opposite_ok p hp).2) (fun _ _ => rfl)

theorem occupancy_full (S : Finset (Point 4)) {p} (hp : p ∈ anchors S 2) :
    16 ≤ occupancy S p := by
  obtain ⟨hg, sub⟩ := Finset.mem_filter.mp hp
  obtain ⟨hc,hp'⟩ := full_geometry p hg
  rw [← hc]
  exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨sub hx,hp' x hx⟩)

theorem pair_capacity (S : Finset (Point 4)) {p} (hp : p ∈ box 4 2) :
    (anchors S 1).card ≤ occupancy S p * occupancy S (opposite 4 p) := by
  rw [occupancy, occupancy, ← Finset.card_product]
  let f (a : Point 4) := (unitCorner 4 a p,unitCorner 4 a (opposite 4 p))
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    change a ∈ (box 4 (4-1)).filter (fun v => vertices 4 1 v ⊆ S) at ha
    obtain ⟨hg,sub⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1,h2,_⟩ := corner_geometry p hp a hg
    obtain ⟨h3,h4,_⟩ := corner_geometry _ (opposite_ok p hp).1 a hg
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨sub h1,h2⟩,Finset.mem_filter.mpr ⟨sub h3,h4⟩⟩
  · intro a ha b hb hab
    change a ∈ (box 4 (4-1)).filter (fun v => vertices 4 1 v ⊆ S) at ha
    change b ∈ (box 4 (4-1)).filter (fun v => vertices 4 1 v ⊆ S) at hb
    have e := congrArg (fun q : Point 4 × Point 4 => coordMin 4 q.1 q.2) hab
    exact (corner_geometry p hp a (Finset.mem_filter.mp ha).1).2.2.symm.trans
      (e.trans (corner_geometry p hp b (Finset.mem_filter.mp hb).1).2.2)

theorem full_count_le (S : Finset (Point 4)) (hS : S.card ≤ 81) : (anchors S 2).card ≤ 5 := by
  have h (p) : 16 * full S p ≤ occupancy S p := by
    unfold full
    split <;> rename_i hp
    · simpa using occupancy_full S hp
    · simp
  have := Finset.sum_le_sum (s := box 4 2) (fun p _ => h p)
  rw [← Finset.mul_sum, sum_full, sum_occupancy] at this
  omega

private theorem eight_of_product {u v : ℕ} (h : 13 ≤ u*v) : 8 ≤ u+v := by
  by_contra! h'
  have hu : u ≤ 7 := by omega
  interval_cases u <;> omega

theorem packing_if_units (S : Finset (Point 4)) (hS : S.card ≤ 81)
    (ha : 0 < (anchors S 1).card) : (anchors S 2).card ≤ 4 := by
  have h (p) (hp : p ∈ box 4 2) : 1 + 15 * full S p ≤ occupancy S p := by
    have cap := pair_capacity S hp
    unfold full
    split <;> rename_i hf
    · simpa using occupancy_full S hf
    · by_contra! bad
      simp at bad
      rw [show occupancy S p = 0 by omega] at cap
      rw [Nat.zero_mul] at cap
      omega
  have := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_full, sum_occupancy] at this
  have bc : (box 4 2).card = 16 := box_card 4 2
  simp only [Finset.sum_const, bc, nsmul_eq_mul, Nat.mul_one] at this
  omega

theorem packing_if_thirteen (S : Finset (Point 4)) (hS : S.card ≤ 81)
    (ha : 13 ≤ (anchors S 1).card) : (anchors S 2).card ≤ 1 := by
  have h (p) (hp : p ∈ box 4 2) :
      8 + 9 * (full S p + full S (opposite 4 p)) ≤ occupancy S p + occupancy S (opposite 4 p) := by
    have hprod := ha.trans (pair_capacity S hp)
    have hp0 : 0 < occupancy S p := Nat.pos_of_ne_zero (fun he => by simp [he] at hprod)
    have hq0 : 0 < occupancy S (opposite 4 p) := Nat.pos_of_ne_zero (fun he => by simp [he] at hprod)
    have d := eight_of_product hprod
    unfold full
    split <;> rename_i e <;> split <;> rename_i f
    · have := occupancy_full S e; have := occupancy_full S f; omega
    · have := occupancy_full S e; omega
    · have := occupancy_full S f; omega
    · omega
  have := Finset.sum_le_sum h
  have bc : (box 4 2).card = 16 := box_card 4 2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_opp (full S), sum_opp (occupancy S),
    Finset.sum_const, bc, nsmul_eq_mul] at this
  rw [sum_full S, sum_occupancy S] at this
  omega

end CubeGrid
