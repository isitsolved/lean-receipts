import HeZhangSphere.ParallelLevelCountsMass
import HeZhangSphere.Branch600Link

namespace HeZhang.FacialMap.Sphere.ParallelLevelCounts
open Site Fold Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem highShore_eq {h : ℕ} (pos : 0 < h) :
    highShore P r (fun q : Face G => decide (6*h ≤ height P r (corner q))) (h-1) =
      (fun x => decide (h ≤ level P r x)) := by
  classical
  let s (q : Face G) := decide (6*h ≤ height P r (corner q))
  have root : s r = false := by simp [s,root_height,show ¬6*h ≤ 0 by omega]
  funext x
  by_cases hx : h ≤ level P r x
  · have strict : Strict s true x := (full_level_strict_iff P r h x).mpr (Or.inl hx)
    have kx : h-1 < level P r x := by omega
    simp [highShore,highPart,root,strict,kx,hx,s]
  · have kx : ¬h-1 < level P r x := by omega
    simp [highShore,highPart,root,kx,hx,s]

private theorem root_external_neighbor {x : Fin n} (xr : x ∈ r.val) :
    ∃ w ∈ G.neighbors x, w ∉ r.val := by
  classical
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  by_contra! all
  have sub : (G.neighbors x).toFinset ⊆ ({a,b} : Finset (Fin n)) := by
    intro w wmem
    have xw := List.mem_toFinset.mp wmem
    have tw := Disk.facial_induced xw xr (all w xw)
    rcases Disk.two_rim_options ta tb ab tw with rfl|rfl <;> simp
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at le
  simp [ab] at le

private theorem fullEar_one_of_external {x w : Fin n} (xr : x ∈ r.val)
    (black : P.part x = false) (xw : w ∈ G.neighbors x) (wr : w ∉ r.val) :
    FullEar P r 1 w := by
  have white : P.part w = true := by simp [P.cross _ _ xw,black]
  have hx := incident_height (P := P) xr
  have hbound := height_le_step r (MeshStep.across (P := P) xw)
  have hmod := height_mod P r (center w)
  simp [phase,black,white] at hx hbound hmod
  have wh : height P r (center w) = 4 := by omega
  refine ⟨white,by omega,fun q wq => ?_⟩
  have rad := height_of_radius P r wq
  have near := lower_incident_center P r (q := q) (fun e => wr (e ▸ wq))
  obtain ⟨_,_,low⟩ := near
  simp [phase,white,wh] at rad
  omega

private theorem different_black_external_neighbors {x y w : Fin n} (xy : x ≠ y)
    (xr : x ∈ r.val) (yr : y ∈ r.val) (xb : P.part x = false) (yb : P.part y = false)
    (xw : w ∈ G.neighbors x) (yw : w ∈ G.neighbors y) (wr : w ∉ r.val) : False := by
  obtain ⟨L⟩ := Branch600.link_exists (G := G) w
  obtain ⟨i,hi⟩ := L.neighbors x (G.symmetric _ _ xw)
  obtain ⟨j,hj⟩ := L.neighbors y (G.symmetric _ _ yw)
  have ne : i ≠ j := fun e => xy (hi.symm.trans (e ▸ hj))
  have third : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (ne rfl) | exact ⟨0,by decide,by decide⟩ |
        exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
  obtain ⟨k,ki,kj⟩ := third
  let q := L.face k
  have rq : r ≠ q := fun eq => wr (eq.symm ▸ L.incident k)
  have xq : x ∈ q.val := hi ▸ (touch_ends ((L.touches k i).mpr ki)).2
  have yq : y ∈ q.val := hj ▸ (touch_ends ((L.touches k j).mpr kj)).2
  have touch := (Disk.two_common_touch rq xy xr xq yr yq).1
  have cross := P.cross x y (touch_adj (List.mem_toFinset.mp r.property) touch)
  simp [xb,yb] at cross

/-- Both black vertices of a square root have distinct external white
neighbours. Each gives an actual full ear at the first positive layer. -/
theorem fullEars_card_one (sq : r.val.length = 4) : (fullEars P r 1).card = 2 := by
  classical
  have whites := face_whites P r
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
  obtain ⟨ar,aw⟩ := List.mem_filter.mp ha
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have xr := (touch_ends tx).2
  have yr := (touch_ends ty).2
  have xb : P.part x = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp r.property) tx),aw]
  have yb : P.part y = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp r.property) ty),aw]
  obtain ⟨w,xw,wr⟩ := root_external_neighbor r xr
  obtain ⟨z,yz,zr⟩ := root_external_neighbor r yr
  have wz : w ≠ z := fun eq =>
    different_black_external_neighbors P r xy xr yr xb yb xw (eq.symm ▸ yz) wr
  have wm := (mem_fullEars P r).mpr (fullEar_one_of_external P r xr xb xw wr)
  have zm := (mem_fullEars P r).mpr (fullEar_one_of_external P r yr yb yz zr)
  have lower := Finset.one_lt_card.mpr ⟨w,wm,z,zm,wz⟩
  have upper := fullEars_card_le_two P r sq (h := 1) (by decide)
  omega

/-- An actual full six-edge layer with exactly two ears, above the first
layer, is terminal. The square cap is at this very corner height and
has the root color. -/
theorem full_six_two_ears_terminal (sq : r.val.length = 4) {h : ℕ} (h2 : 2 ≤ h)
    (six : boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) = 6)
    (ears : (fullEars P r h).card = 2)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    ∃ q : Face G, q.val.length = 4 ∧ height P r (corner q) = 6*h ∧
      (∀ x, h ≤ level P r x → x ∈ q.val ∧ level P r x = h) ∧
      ∀ c : Face G → ZMod 3, (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c q = c r := by
  classical
  let s (q : Face G) := decide (6*h ≤ height P r (corner q))
  have root : s r = false := by simp [s,root_height,show ¬6*h ≤ 0 by omega]
  have mass := full_level_mass P r h
  change 3 * (-charge P s true + ((fullEars P r h).card : ℤ)) =
    (boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) : ℤ) at mass
  rw [six,ears] at mass
  have zero : charge P s (!s r) = 0 := by rw [root]; change charge P s true = 0; omega
  have cut : BoundaryAt s (level P r) (h-1) := Branch330.full_level_boundary P r h (by omega)
  have rs := highShore_eq P r (show 0 < h by omega)
  change highShore P r s (h-1) = _ at rs
  have width : boundaryLength (G := G) (highShore P r s (h-1)) = 6 := by rw [rs,six]
  obtain ⟨q,ql,qh,inside,color⟩ :=
    Disk.cap_of_balanced_six P r sq cut zero (by omega) width separate noThree
  have ht : height P r (corner q) = 6*h := by omega
  refine ⟨q,ql,ht,fun x hx => ?_,color⟩
  have xq : x ∈ q.val := inside x (by rw [rs]; exact decide_eq_true hx)
  refine ⟨xq,?_⟩
  have rad := height_of_radius P r xq
  rw [ht] at rad
  unfold level at hx ⊢
  cases col : P.part x <;> simp [phase,col] at rad <;> omega

/-- At a separated square root, two surviving full ears force at least
nine crossings at any level above the first whose next centroid shore
is nonempty. The nontrivial three-edge seam is the sole additional
excluded cut configuration. -/
theorem full_width_at_least_nine_of_two_ears_next (sq : r.val.length = 4)
    {h : ℕ} (h2 : 2 ≤ h) (ears : 2 ≤ (fullEars P r h).card)
    (next : ∃ x, h+1 ≤ level P r x) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    9 ≤ boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) := by
  classical
  let R (x : Fin n) := decide (h ≤ level P r x)
  have upper := fullEars_card_le_two P r sq (show 0 < h by omega)
  have exactEars : (fullEars P r h).card = 2 := by omega
  obtain ⟨x,hx⟩ := next
  obtain ⟨y,xy⟩ := List.exists_mem_of_length_pos (l := G.neighbors x) (by rw [G.cubic]; decide)
  have yHigh : h ≤ level P r y := by
    cases c : P.part x
    · have := level_step r xy c
      omega
    · have col : P.part y = false := by simp [P.cross _ _ xy,c]
      have := level_step r (G.symmetric _ _ xy) col
      omega
  have xIn : R x = true := decide_eq_true (by omega)
  have yIn : R y = true := decide_eq_true yHigh
  have xyNe : x ≠ y := fun eq => (G.simple x).2 (eq ▸ xy)
  have highLarge : largeShore R := ⟨x,y,xIn,yIn,xyNe⟩
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨b,c,bc,bt,ct⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have rootOut {v : Fin n} (vr : v ∈ r.val) : R v = false := by
    have low := incident_height (P := P) vr
    apply decide_eq_false
    unfold level
    cases col : P.part v <;> simp [phase,col] at low <;> omega
  have bOut := rootOut (touch_ends bt).2
  have cOut := rootOut (touch_ends ct).2
  have lowLarge : largeShore (fun v => !R v) := ⟨b,c,by simp [bOut],by simp [cOut],bc⟩
  have boundaryLo := at_least_three_crossings (G := G) R ⟨x,xIn⟩ ⟨b,bOut⟩
  have notThree : boundaryLength (G := G) R ≠ 3 :=
    fun eq => noThree ⟨R,eq,highLarge,lowLarge⟩
  have notSix : boundaryLength (G := G) R ≠ 6 := by
    intro eq
    obtain ⟨_,_,_,inside,_⟩ := full_six_two_ears_terminal P r sq h2 eq exactEars separate noThree
    have hxeq := (inside x (by omega)).2
    omega
  have mass := layer_disk_mass P r h
  change 3 * _ = (boundaryLength (G := G) R : ℤ) at mass
  change 9 ≤ boundaryLength (G := G) R
  omega

private theorem ear_history {h j : ℕ} (positive : 0 < h) (hj : h ≤ j) :
    (fullEars P r j).card ≤ (fullEars P r h).card := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (full_ears_nonincreasing P r (show 0 < k by omega)).trans ih

/-- A constant-level cut with two low white ears and a nonempty high
component forces every strictly earlier full layer above the first to
have at least nine crossings. This also applies when the cut retains
only a subset of the high components. -/
theorem full_earlier_width_of_two_lowWhites (sq : r.val.length = 4)
    {s k h} (h2 : 2 ≤ h) (hk : h ≤ k) (cut : BoundaryAt s (level P r) k)
    (ears : 2 ≤ (lowWhites P r s k).card)
    (nonempty : 0 < boundaryLength (G := G) (highShore P r s k))
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    9 ≤ boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) := by
  classical
  have earBound := Finset.card_le_card (lowWhites_subset_fullEars P r cut)
  have earlier : 2 ≤ (fullEars P r h).card :=
    ears.trans (earBound.trans (ear_history P r (by omega) (show h ≤ k+1 by omega)))
  obtain ⟨d,hd⟩ := Finset.card_pos.mp nonempty
  have inside := (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hd).2).1
  have hi : k < level P r d.val.1 := (of_decide_eq_true inside).1
  exact full_width_at_least_nine_of_two_ears_next P r sq h2 earlier
    ⟨d.val.1,by omega⟩ separate noThree

/-- A full nine-edge level whose black-minus-white strict mass is at
most one forces every earlier full level above the first to have at
least nine crossings. This uses actual ear ancestry and holds without
assuming a single circle or a saddle-free region. -/
theorem full_nine_charge_le_one_excludes_earlier_six (sq : r.val.length = 4)
    {h j : ℕ} (h2 : 2 ≤ h) (hj : h < j)
    (nine : boundaryLength (G := G) (fun x => decide (j ≤ level P r x)) = 9)
    (charge_le : -charge P (fun q : Face G => decide (6*j ≤ height P r (corner q))) true ≤ 1)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    9 ≤ boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) := by
  classical
  have mass := full_level_mass P r j
  dsimp only at mass
  rw [nine] at mass
  have two : 2 ≤ (fullEars P r j).card := by omega
  have ninePos : 0 < boundaryLength (G := G) (fun x => decide (j ≤ level P r x)) := by omega
  obtain ⟨d,hd⟩ := Finset.card_pos.mp ninePos
  have inside := (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hd).2).1
  have hi : j ≤ level P r d.val.1 := of_decide_eq_true inside
  exact full_width_at_least_nine_of_two_ears_next P r sq h2
    (two.trans (ear_history P r (by omega) hj.le)) ⟨d.val.1,by omega⟩ separate noThree

end HeZhang.FacialMap.Sphere.ParallelLevelCounts
#print axioms HeZhang.FacialMap.Sphere.ParallelLevelCounts.full_six_two_ears_terminal
#print axioms HeZhang.FacialMap.Sphere.ParallelLevelCounts.full_width_at_least_nine_of_two_ears_next
#print axioms HeZhang.FacialMap.Sphere.ParallelLevelCounts.full_nine_charge_le_one_excludes_earlier_six
#print axioms HeZhang.FacialMap.Sphere.ParallelLevelCounts.full_earlier_width_of_two_lowWhites
#print axioms HeZhang.FacialMap.Sphere.ParallelLevelCounts.fullEars_card_one
