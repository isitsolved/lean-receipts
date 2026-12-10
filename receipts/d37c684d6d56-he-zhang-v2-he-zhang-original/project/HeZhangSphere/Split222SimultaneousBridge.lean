import HeZhangSphere.Split222SimultaneousHistory

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
open Branch330 (highComponent highComponent_iff)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem high_tip_level {g : Face G} {x : Fin n} {K : ℕ}
    (gH : height P r (corner g) = 6*(K+1)) (mem : x ∈ highs P r g false) :
    level P r x = K+1 := by
  obtain ⟨on,black,high⟩ := (high_mem P r).mp mem
  have radius := height_of_radius P r on
  simp [phase,black,gH] at radius
  unfold level
  omega

private theorem high_tip_pair_covers {g t : Face G} {x y z : Fin n}
    (sq : r.val.length = 4) (gt : g ≠ t) (gs : 2 ≤ arity P r g) (ts : 2 ≤ arity P r t)
    (xy : x ≠ y) (hx : x ∈ highs P r g false) (hy : y ∈ highs P r g false)
    (hz : z ∈ highs P r g false) : z = x ∨ z = y := by
  classical
  by_contra other
  have zx : z ≠ x := fun eq => other (Or.inl eq)
  have zy : z ≠ y := fun eq => other (Or.inr eq)
  have size := packing_length [z,x,y] (highs P r g false) (by simp [zx,zy,xy])
    (by simp [hx,hy,hz])
  simp [simultaneous_high_black_count P r sq gt gs ts] at size

private theorem restored_component_const {L : ℕ} {R : Fin n → Bool}
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → L ≤ level P r y → R y = true)
    {x y : Fin n} (path : PrimalPath (G := G) (fun v => L ≤ level P r v) x y) :
    R x = R y := by
  induction path with
  | refl => rfl
  | @tail u v prev step ih =>
    have eq : R u = R v := by
      cases hu : R u <;> cases hv : R v
      · rfl
      · exact False.elim (Bool.false_ne_true (hu.symm.trans
          (closed v u hv (G.symmetric _ _ step.1) step.2.1)))
      · exact False.elim (Bool.false_ne_true (hv.symm.trans (closed u v hu step.1 step.2.2)))
      · rfl
    exact ih.trans eq

private theorem track_origin_wedge {q p : Face G} {b u : Fin n}
    (track : Track P r q b p u) : HighWedge P r q b := by
  induction track with
  | start _ wedge => exact wedge
  | step _ _ _ ih => exact ih

/-- The two orientations put the same common old cap and their own
side cap into the restored nonroot shore. The other side cap is
excluded by the split at the inward saddle. -/
theorem same_height_rotated_cap_membership {q t : Face G} {K : ℕ}
    (d : IntegerSplitHistory P r q t K) (e : IntegerSplitHistory P r t q K)
    (sq : r.val.length = 4) (pos : 0 < K) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1))
    (noThree : ¬∃ Q : Fin n → Bool, boundaryLength (G := G) Q = 3 ∧
      largeShore Q ∧ largeShore (fun v => !Q v))
    {g : Face G} {u v wu wv a : Fin n}
    (landingQ : Lands P r q u (.integer g wu)) (landingT : Lands P r t v (.integer g wv))
    (ag : a ∈ g.val) :
    ∃ b₁ b₂, b₁ ∈ highs P r q false ∧ b₂ ∈ highs P r t false ∧
      IntegerSplitHistory.CapPair P r d a b₁ ∧
      IntegerSplitHistory.CapPair P r e a b₂ ∧ highComponent P r (K+1) b₁ b₂ = false := by
  classical
  have one {q t : Face G} (d : IntegerSplitHistory P r q t K)
      (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
      (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1)) :
      (∀ x ∈ highs P r q false, IntegerSplitHistory.oldHigh P r d x = true) ∧
      (∀ x y, x ∈ highs P r t false → y ∈ highs P r t false → x ≠ y →
        IntegerSplitHistory.oldHigh P r d x ≠ IntegerSplitHistory.oldHigh P r d y) ∧
      ∀ x y, highComponent P r (K+1) x y = true →
        IntegerSplitHistory.oldHigh P r d x = IntegerSplitHistory.oldHigh P r d y := by
    have side := split_descent_saddle_nonroot P r d.matching sq pos qt qs ts qH tH
      d.repaired d.bands d.below d.move d.split d.blackLevel d.whiteLevel d.first
      d.flat (d.zero _) d.matched noThree
    obtain ⟨outs,z,zH,zb,zPure⟩ := simultaneous_split_retained_high P r sq qt qs ts qH tH
      d.repaired d.move d.first d.flat
    obtain ⟨_,closed,_⟩ := splitHighShore_closed P r d.matching qH d.repaired d.bands d.move
      d.split d.blackLevel d.whiteLevel d.first d.flat d.matched
    let R := IntegerSplitHistory.oldHigh P r d
    have each {x} (xm : x ∈ highs P r q false) : R x = true := by
      have xb : x ≠ d.black := by
        rintro rfl
        obtain ⟨c,proper⟩ := face_three_color G
        exact qt (around_distinct G c proper ((high_mem P r).mp xm).1 d.move.start.onFace
          ((saddle_root_color P r c proper qs).trans (saddle_root_color P r c proper ts).symm))
      have pure : Strict d.shore (!d.shore r) x := side ▸ outs x xm
      simp [R,IntegerSplitHistory.oldHigh,splitHighShore,high_tip_level P r qH xm,xb,pure]
    have splitTips : R d.black ≠ R z := by
      have bz : (R d.black = true) ↔ d.shore d.target = !d.shore r := by
        simp [R,IntegerSplitHistory.oldHigh,splitHighShore,d.blackLevel]
      have zz : (R z = true) ↔ d.shore t = !d.shore r := by
        have on : Strict d.shore (!d.shore r) z ↔ d.shore t = !d.shore r :=
          ⟨fun h => h t ((high_mem P r).mp zH).1,fun h => h ▸ zPure⟩
        simp [R,IntegerSplitHistory.oldHigh,splitHighShore,zb,high_tip_level P r tH zH,on]
      intro equal
      have same := bz.symm.trans ((congrArg (fun k : Bool => k = true) equal).to_iff.trans zz)
      exact d.split (by
        cases h : d.shore t <;> cases i : d.shore d.target <;> cases j : d.shore r <;>
          simp_all)
    have bm : d.black ∈ highs P r t false := (high_mem P r).mpr
      ⟨d.move.start.onFace,d.move.start.black,d.move.start.high⟩
    refine ⟨fun _ hx => each hx,?_,?_⟩
    · intro x y hx hy xy
      rcases high_tip_pair_covers P r sq qt.symm ts qs zb.symm bm zH hx with rfl|rfl
      · rcases high_tip_pair_covers P r sq qt.symm ts qs zb.symm bm zH hy with rfl|rfl
        · exact False.elim (xy rfl)
        · exact splitTips
      · rcases high_tip_pair_covers P r sq qt.symm ts qs zb.symm bm zH hy with rfl|rfl
        · exact Ne.symm splitTips
        · exact False.elim (xy rfl)
    · intro x y path
      exact restored_component_const P r closed ((highComponent_iff P r).mp path).2
  have uq : u ∈ highs P r q false := by
    have h : HighWedge P r q u := by
      cases landingQ with | integer track _ _ => exact track_origin_wedge P r track
    exact (high_mem P r).mpr ⟨h.onFace,h.black,h.high⟩
  have vt : v ∈ highs P r t false := by
    have h : HighWedge P r t v := by
      cases landingT with | integer track _ _ => exact track_origin_wedge P r track
    exact (high_mem P r).mpr ⟨h.onFace,h.black,h.high⟩
  have peer {q t : Face G} {u : Fin n} (qt : q ≠ t)
      (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (um : u ∈ highs P r q false) :
      ∃ x ∈ highs P r q false, x ≠ u := by
    have nd := ((G.facial _ (List.mem_toFinset.mp q.property)).1).filter
      (fun x => (P.part x == false) && decide (height P r (corner q) < height P r (center x)))
    change (highs P r q false).Nodup at nd
    have card : 1 < (highs P r q false).toFinset.card := by
      rw [List.toFinset_card_of_nodup nd,simultaneous_high_black_count P r sq qt qs ts]
      decide
    obtain ⟨x,xm,y,ym,xy⟩ := Finset.one_lt_card.mp card
    by_cases eq : x = u
    · exact ⟨y,List.mem_toFinset.mp ym,eq ▸ xy.symm⟩
    · exact ⟨x,List.mem_toFinset.mp xm,eq⟩
  obtain ⟨b₁,bq,bu⟩ := peer qt qs ts uq
  obtain ⟨b₂,bt,bv⟩ := peer qt.symm ts qs vt
  obtain ⟨onQ,splitT,alongD⟩ := one d qt qs ts qH tH
  obtain ⟨onT,splitQ,alongE⟩ := one e qt.symm ts qs tH qH
  have ua := (integer_landing_common_component P r qH landingQ ag).2
  have va := (integer_landing_common_component P r tH landingT ag).2
  have aD : IntegerSplitHistory.oldHigh P r d a = true := (alongD _ _ ua).symm.trans (onQ _ uq)
  have aE : IntegerSplitHistory.oldHigh P r e a = true := (alongE _ _ va).symm.trans (onT _ vt)
  have vD : IntegerSplitHistory.oldHigh P r d v = true := (alongD _ _ va).trans aD
  have uE : IntegerSplitHistory.oldHigh P r e u = true := (alongE _ _ ua).trans aE
  have b₁out : IntegerSplitHistory.oldHigh P r e b₁ = false := by
    exact Bool.eq_false_iff.mpr (fun h => splitQ _ _ uq bq bu.symm (uE.trans h.symm))
  have b₂out : IntegerSplitHistory.oldHigh P r d b₂ = false := by
    exact Bool.eq_false_iff.mpr (fun h => splitT _ _ vt bt bv.symm (vD.trans h.symm))
  refine ⟨b₁,b₂,bq,bt,⟨aD,onQ _ bq,?_⟩,⟨aE,onT _ bt,?_⟩,?_⟩
  · exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (b₁out.symm.trans ((alongE _ _ h).symm.trans aE)))
  · exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (b₂out.symm.trans ((alongD _ _ h).symm.trans aD)))
  · exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (b₂out.symm.trans ((alongD _ _ h).symm.trans (onQ _ bq))))

/-- Under the balanced quotas the two same-height repair orientations
either attain the forcing budget, or the common integer-peak high
component has perimeter six and the distinct side components have
perimeter three. Both side components are single centroids. -/
theorem same_height_integer_forcing_or_small_caps {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (K : ℕ) (g : Face G) (a b₁ b₂ : Fin n),
        0 < K ∧ height P r (corner t) = 6*(K+1) ∧
        6*(K+1) < height P r (corner g) ∧ a ∈ g.val ∧
        boundaryLength (G := G) (highComponent P r (K+1) a) = 6 ∧
        boundaryLength (G := G) (highComponent P r (K+1) b₁) = 3 ∧
        boundaryLength (G := G) (highComponent P r (K+1) b₂) = 3 ∧
        highComponent P r (K+1) a b₁ = false ∧
        highComponent P r (K+1) a b₂ = false ∧
        highComponent P r (K+1) b₁ b₂ = false ∧
        (∀ x, highComponent P r (K+1) b₁ x = true ↔ x = b₁) ∧
        (∀ x, highComponent P r (K+1) b₂ x = true ↔ x = b₂) ∧
        b₁ ∈ highs P r q false ∧ b₂ ∈ highs P r t false ∧
        ∃ u v w₁ w₂, Lands P r q u (.integer g w₁) ∧ Lands P r t v (.integer g w₂) := by
  rcases same_height_integer_both_histories P r part ac bc cc qa qb qc ra sq separated noThree
    qs ts qt equal with done|⟨K,pos,tH,⟨d⟩,⟨e⟩⟩
  · exact Or.inl done
  have qH := equal.trans tH
  obtain ⟨g,u,v,wu,wv,landingQ,landingT⟩ :=
    common_integer_landing P r part ac bc cc qa qb qc ra sq qs ts qt
  obtain ⟨a,ag⟩ := List.exists_mem_of_length_pos (l := g.val) (by
    have := (G.facial _ (List.mem_toFinset.mp g.property)).2
    omega)
  have peak := (integer_landing_common_component P r qH landingQ ag).1
  obtain ⟨b₁,b₂,bq,bt,forward,backward,apart⟩ := same_height_rotated_cap_membership P r d e
    sq pos qt qs ts qH tH noThree landingQ landingT ag
  obtain ⟨six,three₁,three₂⟩ := same_height_paired_cap_perimeters P r d e sq pos qs ts qH tH peak
    ag noThree forward backward
  have dh := (splitHighShore_closed P r d.matching qH d.repaired d.bands d.move d.split
    d.blackLevel d.whiteLevel d.first d.flat d.matched).1 b₁ forward.2.1
  have eh := (splitHighShore_closed P r e.matching tH e.repaired e.bands e.move e.split
    e.blackLevel e.whiteLevel e.first e.flat e.matched).1 b₂ backward.2.1
  exact .inr ⟨K,g,a,b₁,b₂,pos,tH,peak,ag,six,three₁,three₂,forward.2.2,backward.2.2,apart,
    split_three_component_singleton P r (by omega) dh three₁ noThree,
    split_three_component_singleton P r (by omega) eh three₂ noThree,
    bq,bt,u,v,wu,wv,landingQ,landingT⟩

#print axioms same_height_rotated_cap_membership
#print axioms same_height_integer_forcing_or_small_caps
end HeZhang.FacialMap.Sphere.Branch222
