import HeZhangSphere.Branch411DoubleTopPorts

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Seam Disk
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem other_rim {g : Face G} {u z} (tz : Touch g.val u z) :
    ∃ e, e ≠ z ∧ Touch g.val u e := by
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp g.property) (touch_ends tz).1
  by_cases az : a = z
  · exact ⟨b,az ▸ ab.symm,tb⟩
  · exact ⟨a,az,ta⟩

private theorem fourth_black {g : Face G} {u x b b' : Fin n}
    (ug : u ∈ g.val) (xg : x ∈ g.val) (bg : b ∈ g.val) (b'g : b' ∈ g.val)
    (ub : P.part u = false) (xb : P.part x = false) (bb : P.part b = false)
    (b'b : P.part b' = false) (ux : u ≠ x) (bu : b ≠ u) (bx : b ≠ x)
    (b'u : b' ≠ u) (b'x : b' ≠ x) : b' = b := by
  by_contra ne
  have count := packing_length [b',b,u,x] (g.val.filter (fun v => !P.part v))
    (by simp [ne,b'u,b'x,bu,bx,ux]) (by simp [ug,xg,bg,b'g,ub,xb,bb,b'b])
  have whites := face_whites P g
  have total := (List.filter_append_perm P.part g.val).length_eq
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  simp only [List.length_cons,List.length_nil] at count
  simp only [List.length_append] at total
  omega

/-- If the repaired top band has two pure white flanks on its fan face,
then that face contains the external neighbor of the narrow singleton.
A hexagonal intervening face would produce a third old pure ear. -/
theorem doubleTop_flanks_hit (sq : r.val.length = 4) {t q : Face G} {u z w x y : Fin n}
    (port : DoubleTopPorts P r t z w x y) (arr : Arrival P r q u t z)
    (aw : LowWedge P r t w) (diff : z ≠ w)
    {k f} (rep : Repaired P r k t f) {s j} (cut : MissedLevel (G := G) f j s)
    (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (top : height P r (corner t) = 6*(j+2))
    (fan : Fan P r q u) (flanks : ∀ v, Touch q.val u v → Strict s (!s r) v)
    (side : restoreRoot r s q t = !restoreRoot r s q r)
    (xHigh : highShore P r (restoreRoot r s q) (j+1) x = true)
    (xIso : ∀ v ∈ G.neighbors x, highShore P r (restoreRoot r s q) (j+1) v = false) :
    y ∈ q.val := by
  classical
  let S := restoreRoot r s q
  let R := highShore P r S (j+1)
  have old := (rep.rollback_exception P r cut qh.le qs).1
  have earEq : lowWhites P r S (j+1) = {z,w} :=
    doubleTop_ears_eq P r sq old (by omega) side arr.wedge aw diff
  have ears : 2 ≤ (lowWhites P r S (j+1)).card := by simp [earEq,diff]
  have qr : q ≠ r := fun eq => by rw [eq,root_height] at qh; omega
  have xq : x ∉ q.val := by
    intro mem
    have rad := height_of_radius P r mem
    have hx := port.narrow.high
    simp [phase,port.narrow.black] at rad
    omega
  have ux : u ≠ x := fun eq => xq (eq ▸ fan.2.1)
  have zy : z ≠ y := fun eq => port.outside (eq ▸ arr.wedge.1)
  have xz := touch_adj (List.mem_toFinset.mp t.property) port.first
  obtain ⟨g,g',gg',xg,zg,xg',zg'⟩ := edge_faces xz
  have someG : ∃ a : Face G, a ≠ t ∧ x ∈ a.val ∧ z ∈ a.val := by
    by_cases gt : g = t
    · exact ⟨g',fun eq => gg' (gt.trans eq.symm),xg',zg'⟩
    · exact ⟨g,gt,xg,zg⟩
  obtain ⟨a,at',xa,za⟩ := someG
  have aq : a ≠ q := fun eq => arr.leftOld (eq ▸ za)
  have ua := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew za at'
  have ya := other_corners_shared port.external port.narrow.onFace port.outside xa at'
  have atMem := List.mem_toFinset.mp a.property
  have aqMem := List.mem_toFinset.mp q.property
  have uaz := facial_induced arr.across ua za
  have xaz := facial_induced xz xa za
  have xay := facial_induced port.external xa ya
  obtain ⟨e,ez,tae⟩ := other_rim uaz
  have ea := (touch_ends tae).2
  have ue := touch_adj atMem tae
  have tqe := external_touch fan.2.1 arr.across arr.leftOld ue ez
  by_cases ey : e = y
  · exact ey ▸ (touch_ends tqe).2
  obtain ⟨b,bu,tb⟩ := other_rim tae.symm
  obtain ⟨b',b'x,tb'⟩ := other_rim xay.symm
  have ba := (touch_ends tb).2
  have b'a := (touch_ends tb').2
  have bx : b ≠ x := by
    intro eq
    subst b
    exact (two_rim_options xaz xay zy tb.symm).elim ez ey
  have b'u : b' ≠ u := by
    intro eq
    subst b'
    exact (two_rim_options uaz tae ez.symm tb'.symm).elim zy.symm (Ne.symm ey)
  have ew : P.part e = true := by simp [P.cross _ _ ue,fan.1]
  have yw : P.part y = true := by simp [P.cross _ _ port.external,port.narrow.black]
  have eb := touch_adj atMem tb
  have yb' := touch_adj atMem tb'
  have bb : P.part b = false := by simp [P.cross _ _ eb,ew]
  have b'b : P.part b' = false := by simp [P.cross _ _ yb',yw]
  have same := fourth_black P ua xa ba b'a fan.1 port.narrow.black bb b'b ux bu bx b'u b'x
  subst b'
  have bOutside : b ∉ q.val := by
    intro bq
    have eB := facial_induced eb (touch_ends tqe).2 bq
    exact aq (shared_angle_unique bu tb tae.symm eB tqe.symm)
  have pureE := flanks _ tqe
  have eLev := Branch222.exceptional_white_level P r rep cut qh qs (touch_ends tqe).2 ew pureE
  have bHigh : R b = true := Branch222.exceptional_white_external_high P r sq qr old ears
    (touch_ends tqe).2 ew eLev pureE eb bOutside
  have xp : Strict S (!S r) x := (of_decide_eq_true xHigh).2
  have bp : Strict S (!S r) b := (of_decide_eq_true bHigh).2
  have xLev : level P r x = j+2 := by
    have rad := height_of_radius P r port.narrow.onFace
    have hi := port.narrow.high
    simp [phase,port.narrow.black] at rad
    unfold level
    omega
  have yPure := doubleTop_pure_from_two (G.symmetric _ _ port.external) yb' bx.symm xp bp
  have yLev : level P r y = j+1 := by
    have off := xIso y port.external
    have notHigh : ¬ j+1 < level P r y := fun hi =>
      Bool.noConfusion (off.symm.trans (decide_eq_true ⟨hi,yPure⟩))
    rcases level_step r port.external port.narrow.black with same|prev <;> omega
  have yEar : y ∈ lowWhites P r S (j+1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,yw,yLev,yPure⟩
  rw [earEq] at yEar
  obtain rfl|rfl : y = z ∨ y = w := by simpa using yEar
  · exact False.elim (port.outside arr.wedge.1)
  · exact False.elim (port.outside aw.1)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_flanks_hit
