import HeZhangSphere.Branch600Repair

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem Inward.regular_target {q p b w} (a : Inward P r q p b w) : arity P r p ≤ 1 := by
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp p.property) a.target
  have mem {t} (h : Touch p.val w t) : t ∈ lows P r p false := by
    have black : P.part t = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp p.property) h),a.white]
    simp [lows,below,black,(touch_ends h).2,a.flankLow _ h]
  have small := packing_length [x,y] (lows P r p false) (by simp [xy]) (by simp [mem tx,mem ty])
  have cap := caps P r p
  simp at small
  unfold arity
  omega

/-- With three whites at most, there is at most one white port not
touching a fixed black center on a face. -/
private theorem opposite_port {p : Face G} {u x y} (up : u ∈ p.val) (black : P.part u = false)
    (xp : x ∈ p.val) (yp : y ∈ p.val) (wx : P.part x = true) (wy : P.part y = true)
    (ax : ¬Touch p.val u x) (ay : ¬Touch p.val u y) : x = y := by
  by_contra xy
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp p.property) up
  have white {v} (t : Touch p.val u v) : P.part v = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp p.property) t),black]
  have nd : [i,j,x,y].Nodup := by
    simp [ij,xy,show i ≠ x from fun e => ax (e ▸ ti),show i ≠ y from fun e => ay (e ▸ ti),
      show j ≠ x from fun e => ax (e ▸ tj),show j ≠ y from fun e => ay (e ▸ tj)]
  have lim := packing_length _ (p.val.filter P.part) nd (by
    simp [(touch_ends ti).2,(touch_ends tj).2,xp,yp,wx,wy,white ti,white tj])
  have := face_whites P p
  have := (G.facial _ (List.mem_toFinset.mp p.property)).2
  simp at lim
  omega

private theorem prev_at_port {q q' p b b' w} (a : Inward P r q p b w)
    (a' : Inward P r q' p b' w) : q = q' ∧ b = b' := by
  have bOut := ((a.tips P r p).2.mpr rfl).2
  have bOut' := ((a'.tips P r p).2.mpr rfl).2
  have eq := next_white_unique a.target (G.symmetric _ _ a.across) (G.symmetric _ _ a'.across) bOut bOut'
  cases eq
  obtain ⟨c,proper⟩ := face_three_color G
  exact ⟨around_distinct G c proper a.start.onFace a'.start.onFace
    ((a.same_color P r c proper).trans (a'.same_color P r c proper).symm),rfl⟩

private theorem prev_at_wedge {q q' p b b' w w' u} (a : Inward P r q p b w)
    (a' : Inward P r q' p b' w') (wedge : HighWedge P r p u) : q = q' ∧ b = b' := by
  have notTouch {s d z} (step : Inward P r s p d z) : ¬Touch p.val u z :=
    fun t => Nat.lt_asymm wedge.high (step.flankLow _ t.symm)
  have eq := opposite_port P wedge.onFace wedge.black a.target a'.target a.white a'.white (notTouch a) (notTouch a')
  subst w'
  exact prev_at_port P r a a'

/-- Histories keep their initial wedge at an actual integer saddle. -/
inductive Track (q : Face G) (u : Fin n) : Face G → Fin n → Prop where
  | start : 2 ≤ arity P r q → HighWedge P r q u → Track q u q u
  | step {p t b w y} : Track q u p b → Inward P r p t b w → HighWedge P r t y → Track q u t y

theorem Track.wedge {q u p b} (a : Track P r q u p b) : HighWedge P r p b := by cases a <;> assumption

theorem Track.color {q u p b} (a : Track P r q u p b) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) : c p = c r := by
  induction a with
  | start s _ => exact saddle_root_color P r c proper s
  | step _ d _ ih => exact (d.same_color P r c proper).symm.trans ih

theorem Track.unique_origin {q u t v p b} (a : Track P r q u p b) (d : Track P r t v p b) :
    q = t ∧ u = v := by
  induction a with
  | start sa h =>
    cases d with
    | start => exact ⟨rfl,rfl⟩
    | step _ step _ => have := step.regular_target P r; omega
  | step pre step wedge ih =>
    cases d with
    | start sa _ => have := step.regular_target P r; omega
    | step other last _ =>
      obtain ⟨rfl,rfl⟩ := prev_at_wedge P r step last wedge
      exact ih other

/-- The port at a terminal integer peak records its incident white center.
A fractional peak needs just the actual centroid. -/
inductive EndPort (G : Map n) where
  | integer : Face G → Fin n → EndPort G
  | fractional : Fin n → EndPort G

inductive Lands (q : Face G) (u : Fin n) : EndPort G → Prop where
  | integer {p b t w} : Track P r q u p b → Inward P r p t b w → arity P r t = 0 →
      Lands q u (.integer t w)
  | blackEnd {p b} : Track P r q u p b → CenterPeak P r b → Lands q u (.fractional b)
  | whiteEnd {p b w} : Track P r q u p b → w ∈ G.neighbors b → CenterPeak P r w → Lands q u (.fractional w)

theorem Track.lands {q u p b} (track : Track P r q u p b) : ∃ e, Lands P r q u e := by
  classical
  let H := Finset.univ.sup (fun p : Face G => height P r (corner p))
  have bound (p : Face G) : height P r (corner p) ≤ H :=
    Finset.le_sup (f := fun z : Face G => height P r (corner z)) (Finset.mem_univ p)
  generalize eq : H-height P r (corner p) = k
  induction k using Nat.strong_induction_on generalizing p b with
  | h k ih =>
    rcases first_step P r (track.wedge P r) with terminal|⟨w,bw,terminal|⟨t,a⟩⟩
    · exact ⟨_,.blackEnd track terminal⟩
    · exact ⟨_,.whiteEnd track bw terminal⟩
    rcases a.continues P r with peak|⟨v,high⟩
    · exact ⟨_,.integer track a peak⟩
    have up := a.rise
    have cap := bound t
    exact ih _ (show H-height P r (corner t) < k by omega) (track.step a high) rfl

private theorem opposite_color {b w} (adj : w ∈ G.neighbors b) {q t : Face G}
    (bq : b ∈ q.val) (wt : w ∈ t.val) (old : ¬Touch q.val b w) (new : ¬Touch t.val w b)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    c q = c t := by
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,eq⟩ := S.neighbors _ adj
  obtain ⟨u,v,uv,ui,vi⟩ := (by decide : ∀ i : Fin 3, ∃ u v : Fin 3, u ≠ v ∧ u ≠ i ∧ v ≠ i) i
  have touch {j} (ji : j ≠ i) : Touch (S.face j).val b w := eq ▸ (S.touches j i).mpr ji
  have dQ {j} (ji : j ≠ i) : c q ≠ c (S.face j) := fun e =>
    old ((around_distinct G c proper bq (S.incident j) e) ▸ touch ji)
  have dT {j} (ji : j ≠ i) : c t ≠ c (S.face j) := fun e =>
    new ((around_distinct G c proper wt (touch_ends (touch ji)).2 e) ▸ (touch ji).symm)
  exact (by decide : ∀ a b u v : ZMod 3, a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ v → a = b)
    _ _ _ _ (dQ ui) (dQ vi) (dT ui) (dT vi)
    (fun e => uv (S.faces (around_distinct G c proper (S.incident u) (S.incident v) e)))

private theorem white_incoming_unique {q u t v p b p' b' w} (a : Track P r q u p b)
    (d : Track P r t v p' b') (bw : w ∈ G.neighbors b) (bw' : w ∈ G.neighbors b')
    (peak : CenterPeak P r w) : q = t ∧ u = v := by
  obtain ⟨S⟩ := link_exists (G := G) w
  obtain ⟨c,proper⟩ := face_three_color G
  have source {q u p b} (a : Track P r q u p b) (bw : w ∈ G.neighbors b)
      {i} (e : S.nbr i = b) : c (S.face i) = c r := by
    have wedge := a.wedge P r
    have same := opposite_color bw wedge.onFace (S.incident i)
      (fun h => Nat.lt_asymm (wedge.low w h) (peak.1 p (touch_ends h).2))
      (fun h => ((S.touches i i).mp (e ▸ h)) rfl) c proper
    exact same.symm.trans (a.color P r c proper)
  obtain ⟨i,ei⟩ := S.neighbors _ (G.symmetric _ _ bw)
  obtain ⟨j,ej⟩ := S.neighbors _ (G.symmetric _ _ bw')
  have ij := S.faces (around_distinct G c proper (S.incident i) (S.incident j)
    ((source a bw ei).trans (source d bw' ej).symm))
  subst j
  have bb := ei.symm.trans ej
  cases bb
  have pp := around_distinct G c proper (a.wedge P r).onFace (d.wedge P r).onFace
    ((a.color P r c proper).trans (d.color P r c proper).symm)
  subst p'
  exact a.unique_origin P r d

theorem Lands.unique_origin {q u t v e} (a : Lands P r q u e) (d : Lands P r t v e) :
    q = t ∧ u = v := by
  cases a with
  | integer track step _ =>
    cases d with
    | integer other last _ =>
      obtain ⟨rfl,rfl⟩ := prev_at_port P r step last
      exact track.unique_origin P r other
  | blackEnd track peak =>
    cases d with
    | blackEnd other _ =>
      obtain ⟨c,proper⟩ := face_three_color G
      have same := around_distinct G c proper (track.wedge P r).onFace (other.wedge P r).onFace
        ((track.color P r c proper).trans (other.color P r c proper).symm)
      cases same
      exact track.unique_origin P r other
    | whiteEnd other bw _ =>
      have w := (other.wedge P r).black
      have x := (track.wedge P r).black
      have cross := P.cross _ _ bw
      simp [w,x] at cross
  | whiteEnd track bw peak =>
    cases d with
    | whiteEnd other bw' _ => exact white_incoming_unique P r track other bw bw' peak
    | blackEnd other _ =>
      have w := (track.wedge P r).black
      have x := (other.wedge P r).black
      have cross := P.cross _ _ bw
      simp [w,x] at cross

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.Lands.unique_origin
