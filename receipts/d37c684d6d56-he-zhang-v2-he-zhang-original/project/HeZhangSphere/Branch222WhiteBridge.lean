import HeZhangSphere.Branch330Peer
import HeZhangSphere.Branch600Link
import HeZhangSphere.LowEars
import HeZhangSphere.PatchContact

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (link_exists)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem low_black_between_high_corners {k : ℕ} {b w : Fin n} {q t : Face G}
    (black : P.part b = false) (bw : w ∈ G.neighbors b)
    (hb : height P r (center b) = 6*k+2) (different : q ≠ t)
    (bq : b ∈ q.val) (bt : b ∈ t.val) (wq : w ∈ q.val) (wt : w ∈ t.val)
    (hq : 6*k+4 < height P r (corner q)) (ht : 6*k+4 < height P r (corner t)) :
    ∃ p : Face G, Fan P r p b ∧ height P r (corner p) = 6*k ∧ w ∉ p.val := by
  obtain ⟨p,bp,ph⟩ := black_has_low_corner P r black
  have kp : height P r (corner p) = 6*k := by omega
  have pq : p ≠ q := fun e => by rw [e] at kp; omega
  have pt : p ≠ t := fun e => by rw [e] at kp; omega
  have away : w ∉ p.val := by
    intro wp
    obtain ⟨L⟩ := link_exists (G := G) w
    obtain ⟨j,jb⟩ := L.neighbors b (G.symmetric _ _ bw)
    obtain ⟨i,ip⟩ := L.corners p wp
    obtain ⟨h,hq'⟩ := L.corners q wq
    obtain ⟨l,lt⟩ := L.corners t wt
    have off {a : Fin 3} (on : b ∈ (L.face a).val) : a ≠ j := by
      apply (L.touches a j).mp
      exact Disk.facial_induced (L.adjacent j) (L.incident a) (jb.symm ▸ on)
    have pi := off (ip.symm ▸ bp)
    have qj := off (hq'.symm ▸ bq)
    have tj := off (lt.symm ▸ bt)
    have ih : i ≠ h := fun e => pq (ip.symm.trans ((congrArg L.face e).trans hq'))
    have il : i ≠ l := fun e => pt (ip.symm.trans ((congrArg L.face e).trans lt))
    have hl : h ≠ l := fun e => different (hq'.symm.trans ((congrArg L.face e).trans lt))
    omega
  exact ⟨p,⟨black,bp,fun f bf fp => by
    rcases triangle_faces bp bq bt pq pt different bf with eq|eq|eq
    · exact False.elim (fp eq)
    · have rad := height_of_radius P r bq
      simp [phase,black,hb] at rad
      rw [eq,kp]
      omega
    · have rad := height_of_radius P r bt
      simp [phase,black,hb] at rad
      rw [eq,kp]
      omega⟩,kp,away⟩

private theorem splice_upper_via {D : Site G → Prop} {a b c : Site G}
    (A : Via D a b) (B : Via D b c) : Via D a c := ⟨A.1,A.2.trans B.2⟩

private theorem upper_via_center {k : ℕ} {q t : Face G} {a : Fin n}
    (qv : a ∈ q.val) (tv : a ∈ t.val) (qh : 6*k+4 < height P r (corner q))
    (th : 6*k+4 < height P r (corner t)) (vh : 6*k+4 < height P r (center a)) :
    Via (fun z => 6*k+4 < height P r z) (corner q) (corner t) :=
  ⟨qh,(Relation.ReflTransGen.single ⟨Spoke.out qv,qh,vh⟩).tail ⟨Spoke.back tv,vh,th⟩⟩

private theorem three_distinct_colors (a o d r : ZMod 3) :
    a ≠ o → a ≠ d → o ≠ d → a ≠ r → o ≠ r → d ≠ r → False := by
  intro ao ad od ar or' dr
  have nd : [a,o,d,r].Nodup := by simp [List.nodup_cons,ao,ad,od,ar,or',dr]
  have size := Finset.card_le_univ ([a,o,d,r].toFinset)
  rw [List.toFinset_card_of_nodup nd,ZMod.card] at size
  contradiction

/-- A white vertex below all three of its corners has at most one black
neighbor at the same original level. Two such neighbors would give two
different opposite corners the root color. -/
theorem low_white_unique_black_neighbor {k : ℕ} {w x y : Fin n}
    (allHigh : ∀ g : Face G, w ∈ g.val → 6*k+4 < height P r (corner g))
    (xw : x ∈ G.neighbors w) (yw : y ∈ G.neighbors w)
    (bx : P.part x = false) (by' : P.part y = false)
    (xh : level P r x = k) (yh : level P r y = k) : x = y := by
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨a,ax⟩ := L.neighbors x xw
  obtain ⟨d,dy⟩ := L.neighbors y yw
  obtain ⟨c,proper⟩ := face_three_color G
  have opposite (l : Fin 3) (black : P.part (L.nbr l) = false) (lev : level P r (L.nbr l) = k) :
      c (L.face l) = c r := by
    have hx : height P r (center (L.nbr l)) = 6*k+2 := by
      have mod := height_mod P r (center (L.nbr l))
      simp [phase,black] at mod
      unfold level at lev
      omega
    obtain ⟨i,j,ij,il,jl⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l :=
      (by decide : ∀ l : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l) l
    have xi := (touch_ends ((L.touches i l).mpr il)).2
    have xj := (touch_ends ((L.touches j l).mpr jl)).2
    obtain ⟨p,fan,pk,_⟩ := low_black_between_high_corners P r black (G.symmetric _ _ (L.adjacent l))
      hx (fun eq => ij (L.faces eq)) xi xj (L.incident i) (L.incident j)
      (allHigh _ (L.incident i)) (allHigh _ (L.incident j))
    have pc := fan_root_color P r c proper fan
    have notRoot {g : Face G} (xg : L.nbr l ∈ g.val) (gh : 6*k+4 < height P r (corner g)) : c g ≠ c r := by
      intro eq
      have gp := around_distinct G c proper xg fan.2.1 (eq.trans pc.symm)
      rw [gp,pk] at gh
      omega
    have diff {a d : Fin 3} (ne : a ≠ d) : c (L.face a) ≠ c (L.face d) :=
      fun eq => ne (L.faces (around_distinct G c proper (L.incident a) (L.incident d) eq))
    apply Classical.byContradiction
    intro wrong
    exact three_distinct_colors _ _ _ _ (diff ij) (diff il) (diff jl)
      (notRoot xi (allHigh _ (L.incident i))) (notRoot xj (allHigh _ (L.incident j))) wrong
  have ca := opposite a (ax.symm ▸ bx) (ax.symm ▸ xh)
  have cd := opposite d (dy.symm ▸ by') (dy.symm ▸ yh)
  have same := L.faces (around_distinct G c proper (L.incident a) (L.incident d) (ca.trans cd.symm))
  exact ax.symm.trans ((congrArg L.nbr same).trans dy)

/-- A dual adjacency above a two-thirds height either has a path
strictly above that height or passes the incoming edge of an actual
two-thirds saddle. A white centroid with three high corners can be
bypassed through the two other black neighbors. -/
theorem upper_white_bridge_or_two_thirds {k : ℕ} {b w : Fin n} {q t : Face G}
    (black : P.part b = false) (bw : w ∈ G.neighbors b)
    (different : q ≠ t) (bq : b ∈ q.val) (bt : b ∈ t.val) (wq : w ∈ q.val) (wt : w ∈ t.val)
    (qh : 6*k+4 < height P r (corner q)) (th : 6*k+4 < height P r (corner t)) :
    Via (fun z => 6*k+4 < height P r z) (corner q) (corner t) ∨
    ∃ p o : Face G, TwoThirds P r p b w o ∧ height P r (center w) = 6*k+4 := by
  classical
  by_cases bh : 6*k+4 < height P r (center b)
  · exact .inl (upper_via_center P r bq bt qh th bh)
  by_cases wh : 6*k+4 < height P r (center w)
  · exact .inl (upper_via_center P r wq wt qh th wh)
  have white : P.part w = true := by simp [P.cross _ _ bw,black]
  have lowBlack {x : Fin n} {a : Face G} (col : P.part x = false) (xa : x ∈ a.val)
      (hi : 6*k+4 < height P r (corner a)) (small : ¬6*k+4 < height P r (center x)) :
      height P r (center x) = 6*k+2 := by
    have rr := height_of_radius P r xa
    have hm := height_mod P r (corner a)
    simp [phase,col] at rr hm
    omega
  have wb : height P r (center w) = 6*k+4 := by
    have rr := height_of_radius P r wq
    have hm := height_mod P r (corner q)
    simp [phase,white] at rr hm
    omega
  obtain ⟨p,fan,pk,wp⟩ := low_black_between_high_corners P r black bw (lowBlack black bq qh bh)
    different bq bt wq wt qh th
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨i,iq⟩ := L.corners q wq
  obtain ⟨j,jt⟩ := L.corners t wt
  have ij : i ≠ j := fun e => different (iq.symm.trans ((congrArg L.face e).trans jt))
  obtain ⟨l,li,lj⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by
    exact (by decide : ∀ i j : Fin 3, i ≠ j → ∃ l, l ≠ i ∧ l ≠ j) i j ij
  let o := L.face l
  have oq : o ≠ q := fun e => li (L.faces (e.trans iq.symm))
  have ot : o ≠ t := fun e => lj (L.faces (e.trans jt.symm))
  have wo : w ∈ o.val := L.incident l
  have ob : b ∉ o.val := fun on => wp (by
    rcases triangle_faces fan.2.1 bq bt (fun e => wp (e.symm ▸ wq))
      (fun e => wp (e.symm ▸ wt)) different on with e|e|e
    · exact e ▸ wo
    · exact False.elim (oq e)
    · exact False.elim (ot e))
  by_cases oh : 6*k+4 < height P r (corner o)
  · obtain ⟨c,proper⟩ := face_three_color G
    have pcol := fan_root_color P r c proper fan
    have different_color {a : Face G} (xa : b ∈ a.val) (ah : 6*k+4 < height P r (corner a)) : c a ≠ c r := by
      intro eq
      have same := around_distinct G c proper xa fan.2.1 (eq.trans pcol.symm)
      rw [same,pk] at ah
      omega
    have qcol := different_color bq qh
    have tcol := different_color bt th
    have across_color {a d : Face G} (wa : w ∈ a.val) (wd : w ∈ d.val) (ad : a ≠ d) : c a ≠ c d :=
      fun h => ad (around_distinct G c proper wa wd h)
    have other_leg {a d : Face G} (wa : w ∈ a.val) (wd : w ∈ d.val) (ad : a ≠ d)
        (aa : 6*k+4 < height P r (corner a)) (dc : c d ≠ c r) (aO : a ≠ o)
        (dO : d ≠ o) : Via (fun z => 6*k+4 < height P r z) (corner a) (corner o) := by
      obtain ⟨x,tx,ux⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
        (List.mem_toFinset.mp o.property) wa wo
      have wx := touch_adj (List.mem_toFinset.mp a.property) tx
      have xw := G.symmetric _ _ wx
      have blackX : P.part x = false := by simp [P.cross _ _ wx,white]
      have xa := (touch_ends tx).2
      have xo := (touch_ends ux).2
      apply upper_via_center P r xa xo aa oh
      by_contra low
      obtain ⟨z,fx,zk,_⟩ := low_black_between_high_corners P r blackX xw (lowBlack blackX xa aa low)
        aO xa xo wa wo aa oh
      have zc := fan_root_color P r c proper fx
      have ac : c a ≠ c r := fun eq => by
        have e := around_distinct G c proper xa fx.2.1 (eq.trans zc.symm)
        rw [e,zk] at aa
        omega
      have oc : c o ≠ c r := fun eq => by
        have e := around_distinct G c proper xo fx.2.1 (eq.trans zc.symm)
        have hh := oh
        rw [e,zk] at hh
        omega
      exact three_distinct_colors _ _ _ _ (across_color wa wo aO) (across_color wa wd ad) (across_color wo wd dO.symm) ac oc dc
    exact .inl (splice_upper_via (other_leg wq wt different qh tcol oq.symm ot.symm)
      (via_symm (other_leg wt wq different.symm th qcol ot.symm oq.symm)))
  · have orad := height_of_radius P r wo
    simp [phase,white,wb] at orad
    have ok : height P r (corner o) = 6*k := by omega
    exact .inr ⟨p,o,⟨fan,bw,wp,wo,ob,ok.trans pk.symm⟩,wb⟩

/-- A shore avoiding the raised black anchor can only use a horizontal
bridge through a different fractional saddle at the junction height. -/
theorem shore_above_two_thirds {u o : Face G} {b v : Fin n} (h : TwoThirds P r u b v o)
    {s : Face G → Bool} (root : Strict s (s r) b)
    (high : ∀ q, s q = !s r → height P r (center v) < height P r (corner q))
    {D : Site G → Prop} (higher : ∀ z, height P r (center v) < height P r z → D z)
    (peers : ∀ w : Fin n, w ≠ v → height P r (center w) = height P r (center v) →
      Critical P r (center w) → D (center w))
    {q t : Face G} (path : Inside (fun a => s a = !s r) q t) : Via D (corner q) (corner t) := by
  obtain ⟨_,k,_,uh,vh⟩ := two_thirds_trace P r h
  have atHigh {a : Face G} (ha : s a = !s r) : D (corner a) := higher _ (high a ha)
  have lift {a d : Face G} (as : s a = !s r) (ds : s d = !s r) (different : a ≠ d)
      {x w : Fin n} (black : P.part x = false) (adj : w ∈ G.neighbors x)
      (xa : x ∈ a.val) (xd : x ∈ d.val) (wa : w ∈ a.val) (wd : w ∈ d.val) : Via D (corner a) (corner d) := by
    have ah : 6*k+4 < height P r (corner a) := by simpa [vh] using high a as
    have dh : 6*k+4 < height P r (corner d) := by simpa [vh] using high d ds
    rcases upper_white_bridge_or_two_thirds P r black adj different xa xd wa wd ah dh with via|⟨p,z,peer,wh⟩
    · exact ⟨atHigh as,via.2.mono (fun _ _ e => ⟨e.1,higher _ (by simpa [vh] using e.2.1),higher _ (by simpa [vh] using e.2.2)⟩)⟩
    have wv : w ≠ v := by
      intro eq
      subst w
      obtain ⟨y,_,_,by',vy,_,_⟩ := edge_faces h.across
      have ne {g : Face G} (side : s g = !s r) : b ∉ g.val := by
        intro bg
        have val := (root _ bg).symm.trans side
        cases hs : s r <;> simp [hs] at val
      have az : a ≠ z := fun e => peer.notShared (e ▸ xa)
      have dz : d ≠ z := fun e => peer.notShared (e ▸ xd)
      rcases triangle_faces wa wd peer.opposite different az dz vy with e|e|e
      · exact ne as (e ▸ by')
      · exact ne ds (e ▸ by')
      have hY := h.fan.2.2 _ by' (fun e => h.outside (e ▸ vy))
      obtain ⟨_,l,_,hp,hw⟩ := two_thirds_trace P r peer
      rw [e,peer.low,hp,uh] at hY
      omega
    have bridge := peers w wv (wh.trans vh.symm) (.inr ⟨p,x,z,peer⟩)
    exact ⟨atHigh as,(Relation.ReflTransGen.single ⟨Spoke.out wa,atHigh as,bridge⟩).tail
      ⟨Spoke.back wd,bridge,atHigh ds⟩⟩
  induction path with
  | nil hs => exact ⟨atHigh hs,.refl⟩
  | snoc prev step mem ih =>
    obtain ⟨d,rfl,rfl⟩ := step
    have front := dart_ends ((faceOf_eq G).mp (rfl : faceOf G d = faceOf G d))
    have back := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G d) = faceOf G (reverseDart G d)))
    change d.val.2 ∈ _ ∧ d.val.1 ∈ _ at back
    have different : faceOf G d ≠ faceOf G (reverseDart G d) := by
      obtain ⟨c,proper⟩ := face_three_color G
      obtain ⟨e,rfl⟩ := (orientations G).surjective d
      cases e with
      | inl e => exact fun h => proper e (congrArg c h)
      | inr e => exact fun h => proper e (congrArg c h.symm)
    have flip := P.cross _ _ (adjacent G d)
    change P.part d.val.2 = !P.part d.val.1 at flip
    cases co : P.part d.val.1
    · exact splice_upper_via ih (lift prev.last mem different co (adjacent G d) front.1 back.2 front.2 back.1)
    · exact splice_upper_via ih (lift prev.last mem different (by simp [flip,co]) (G.symmetric _ _ (adjacent G d))
        front.2 back.1 front.1 back.2)

#print axioms upper_white_bridge_or_two_thirds
#print axioms low_white_unique_black_neighbor
#print axioms shore_above_two_thirds
end HeZhang.FacialMap.Sphere.Branch222
