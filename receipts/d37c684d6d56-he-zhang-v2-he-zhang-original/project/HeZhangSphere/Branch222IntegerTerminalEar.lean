import HeZhangSphere.Branch222IntegerTerminalRays

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Each of two distinct old low ears is the white end of a genuine
integer arrival. The sole low neighbor is the corresponding source
fan, and the other two neighbors are high on the opposite face. -/
theorem old_ear_arrival (sq : r.val.length = 4) {s h} (cut : BoundaryAt s (level P r) h)
    {w z : Fin n} (wm : w ∈ lowWhites P r s h) (zm : z ∈ lowWhites P r s h) (wz : w ≠ z) :
    ∃ (p q : Face G) (b : Fin n), Fan P r p b ∧ Arrival P r p b q w ∧
      height P r (corner q) = 6*(h+1) ∧ level P r b = h ∧ s q = !s r := by
  classical
  obtain ⟨white,wh,pure⟩ := (Finset.mem_filter.mp wm).2
  obtain ⟨p,b,fan,pk,bw,wp⟩ := strict_white_has_fan P r cut white wh pure
  have wb := G.symmetric _ _ bw
  have bRad := height_of_radius P r fan.2.1
  have bHi := fan_black_high P r fan b fan.2.1 fan.1
  have bh : level P r b = h := by
    simp [phase,fan.1] at bRad
    unfold level
    omega
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨i,ib⟩ := L.neighbors b wb
  let q := L.face i
  have wq : w ∈ q.val := L.incident i
  have bq : b ∉ q.val := fun m =>
    (L.touches i i).mp (ib.symm ▸ Disk.facial_induced wb wq m) rfl
  have wMod := height_mod P r (center w)
  have qMod := height_mod P r (corner q)
  have rad := height_of_radius P r wq
  simp [phase,white] at wMod qMod rad
  have wHeight : height P r (center w) = 6*h+4 := by unfold level at wh; omega
  have qSide := pure q wq
  have qLow : ¬ height P r (corner q) ≤ 6*h := by
    intro lo
    have bad := (low_corner_root P r cut lo).symm.trans qSide
    cases sr : s r <;> simp [sr] at bad
  have qHeight : height P r (corner q) = 6*(h+1) := by
    omega
  have wedge : LowWedge P r q w := by
    refine ⟨wq,white,by omega,?_⟩
    intro v tv
    have vq := (touch_ends tv).2
    have wv := touch_adj (List.mem_toFinset.mp q.property) tv
    have vw := G.symmetric _ _ wv
    have black : P.part v = false := by simp [P.cross _ _ wv,white]
    have lev := level_step r vw black
    have diff : level P r v ≠ h := fun atH =>
      bq ((Disk.low_neighbors_unique_with_two_ears P r sq cut wm zm wz vw bw atH bh) ▸ vq)
    have gt : h < level P r v := by omega
    have vm := height_mod P r (center v)
    simp [phase,black] at vm
    unfold level at gt
    omega
  exact ⟨p,q,b,fan,⟨wedge,bw,wp,bq,by omega⟩,qHeight,bh,qSide⟩

theorem arity_of_two_white_wedges {g : Face G} {x y : Fin n} (xy : x ≠ y)
    (ax : LowWedge P r g x) (ay : LowWedge P r g y) : 2 ≤ arity P r g := by
  have none : lows P r g false = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => by
    obtain ⟨bg,black,h⟩ : b ∈ g.val ∧ P.part b = false ∧ height P r (center b) < height P r (corner g) := by
      simpa [lows,below,and_assoc] using hb
    obtain ⟨a,d,ad,ta,td⟩ := two_neighbors (List.mem_toFinset.mp g.property) bg
    have aw : P.part a = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) ta),black]
    have dw : P.part d = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) td),black]
    have clash {v : Fin n} (touch : Touch g.val b v) {w : Fin n} (wed : LowWedge P r g w) : v ≠ w := by
      rintro rfl
      exact (not_lt_of_ge (wed.2.2.2 _ touch.symm).le) h
    have packed := packing_length [a,d,x,y] (g.val.filter P.part)
      (by simp [xy,ad,clash ta ax,clash td ax,clash ta ay,clash td ay])
      (by simp [(touch_ends ta).2,(touch_ends td).2,aw,dw,ax.1,ay.1,ax.2.1,ay.2.1])
    have whites := face_whites P g
    have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
    simp only [List.length_cons,List.length_nil] at packed
    omega)
  have low (v : Fin n) (w : LowWedge P r g v) : v ∈ lows P r g true := by
    simp [lows,below,w.1,w.2.1,w.2.2.1]
  have count := packing_length [x,y] (lows P r g true) (by simp [xy]) (by simp [low _ ax,low _ ay])
  simpa [arity,none] using count

#print axioms old_ear_arrival
#print axioms arity_of_two_white_wedges

end HeZhang.FacialMap.Sphere.Branch222
