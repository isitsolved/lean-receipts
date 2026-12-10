import HeZhangSphere.Branch411DoubleTopShore
import HeZhangSphere.Branch411DoubleCutGain

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Seam Disk
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

structure DoubleTopPorts (t : Face G) (z w x y : Fin n) : Prop where
  narrow : HighWedge P r t x
  first : Touch t.val x z
  second : Touch t.val x w
  external : y ∈ G.neighbors x
  outside : y ∉ t.val
  wide : ∃ c a b, c ∈ t.val ∧ P.part c = true ∧
    height P r (corner t) < height P r (center c) ∧
    Touch t.val c a ∧ Touch t.val c b ∧ a ≠ b

private theorem doubleTop_external_neighbor {t : Face G} {x : Fin n} (xt : x ∈ t.val) :
    ∃ y ∈ G.neighbors x, y ∉ t.val := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨i,rfl⟩ := L.corners t xt
  exact ⟨L.nbr i,L.adjacent i,fun mem => ((L.touches i i).mp (facial_induced (L.adjacent i) xt mem)) rfl⟩

theorem doubleTop_ports (sq : r.val.length = 4) {t z w} (sd : 2 ≤ arity P r t)
    (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w)
    (highBlack : (highs P r t false).length = 3) :
    ∃ x y, DoubleTopPorts P r t z w x y := by
  have cap := caps P r t
  have arity := arity_le_two P r sq t
  unfold Fold.arity at sd arity
  have lowsTwo : (lows P r t true).length = 2 := by omega
  have whiteOne : (highs P r t true).length = 1 := by omega
  have allLow {v : Fin n} (vt : v ∈ t.val) (white : P.part v = true)
      (low : height P r (center v) < height P r (corner t)) : v = z ∨ v = w := by
    by_contra! no
    have members : ∀ i ∈ [v,z,w], i ∈ lows P r t true := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      · simp [lows,below,vt,white,low]
      · simp [lows,below,a.1,a.2.1,a.2.2.1]
      · simp [lows,below,b.1,b.2.1,b.2.2.1]
    have count := packing_length _ _ (show [v,z,w].Nodup by simp [no.1,no.2,diff]) members
    simp [lowsTwo] at count
  obtain ⟨x,wx⟩ := saddle_high_wedge P r (q := t) (by unfold Fold.arity; exact sd)
  obtain ⟨d,e,de,td,te⟩ := two_neighbors (List.mem_toFinset.mp t.property) wx.onFace
  have options {i} (ti : Touch t.val x i) : i = z ∨ i = w :=
    allLow (touch_ends ti).2 (by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) ti),wx.black]) (wx.low i ti)
  have ports : Touch t.val x z ∧ Touch t.val x w := by
    rcases options td with rfl|rfl <;> rcases options te with rfl|rfl
    · exact False.elim (de rfl)
    · exact ⟨td,te⟩
    · exact ⟨te,td⟩
    · exact False.elim (de rfl)
  obtain ⟨y,xy,yt⟩ := doubleTop_external_neighbor wx.onFace
  obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos (show 0 < (highs P r t true).length by omega)
  obtain ⟨ct,cw,high⟩ := (high_mem P r).mp hc
  obtain ⟨d,e,de,td,te⟩ := two_neighbors (List.mem_toFinset.mp t.property) ct
  exact ⟨x,y,wx,ports.1,ports.2,xy,yt,c,d,e,ct,cw,high,td,te,de⟩

private theorem doubleTop_ear {s h t z} (cut : BoundaryAt s (level P r) h)
    (top : height P r (corner t) = 6*(h+1)) (side : s t = !s r)
    (az : LowWedge P r t z) : z ∈ lowWhites P r s h := by
  classical
  obtain ⟨p,u,fan,arr⟩ := low_wedge_predecessor P r az
  have loc := arrival_levels P r fan arr
  have rise := arr.unitRise
  have zh : level P r z = h := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,az.2.1,zh,fun g zg => by
    obtain ⟨v,tv,gv⟩ := common_edge_at_vertex (List.mem_toFinset.mp t.property)
      (List.mem_toFinset.mp g.property) az.1 zg
    have vu : v ≠ u := fun eq => arr.leftNew (eq ▸ (touch_ends tv).2)
    have vlev := loc.2.2.2 v (touch_adj (List.mem_toFinset.mp t.property) tv) vu
    exact (strict_off_level cut (by omega : level P r v ≠ h) (touch_ends tv).2 g (touch_ends gv).2).trans side⟩

theorem doubleTop_pure_from_two {s : Face G → Bool} {d : Bool} {y x b : Fin n}
    (xy : x ∈ G.neighbors y) (by' : b ∈ G.neighbors y) (xb : x ≠ b)
    (xp : Strict s d x) (bp : Strict s d b) : Strict s d y := by
  obtain ⟨L⟩ := link_exists (G := G) y
  obtain ⟨i,rfl⟩ := L.neighbors x xy
  obtain ⟨j,rfl⟩ := L.neighbors b by'
  intro g yg
  obtain ⟨k,rfl⟩ := L.corners g yg
  by_cases ki : k = i
  · have kj : k ≠ j := fun eq => xb (congrArg L.nbr (ki.symm.trans eq))
    exact bp _ (touch_ends ((L.touches k j).mpr kj)).2
  · exact xp _ (touch_ends ((L.touches k i).mpr ki)).2

/-- The two old ears at the top band exhaust its pure plateau whites. -/
theorem doubleTop_ears_eq (sq : r.val.length = 4) {s h t z w}
    (cut : BoundaryAt s (level P r) h) (top : height P r (corner t) = 6*(h+1))
    (side : s t = !s r) (az : LowWedge P r t z) (aw : LowWedge P r t w) (diff : z ≠ w) :
    lowWhites P r s h = {z,w} := by
  classical
  have zm := doubleTop_ear P r cut top side az
  have wm := doubleTop_ear P r cut top side aw
  symm
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  · simpa [diff] using lowWhites_card P r sq cut

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_ports
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_ears_eq
