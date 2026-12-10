import HeZhangSphere.Branch411DoubleTopLocal

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem doubleTop_same_arrival {t p q : Face G} {z u v : Fin n}
    (firstFan : Fan P r p u) (lastFan : Fan P r q v)
    (first : Arrival P r p u t z) (last : Arrival P r q v t z) : p = q ∧ u = v := by
  have h1 := first.unitRise
  have h2 := last.unitRise
  have eqH : height P r (corner p) = height P r (corner q) := by omega
  have levels := arrival_levels P r firstFan first
  have lastV := (arrival_levels P r lastFan last).1
  have uv : u = v := by
    by_contra ne
    have more := levels.2.2.2 v (G.symmetric _ _ last.across) (Ne.symm ne)
    omega
  subst v
  by_cases eq : p = q
  · exact ⟨eq,rfl⟩
  · have bad := firstFan.2.2 q lastFan.2.1 (Ne.symm eq)
    omega

private theorem doubleTop_same_pair {f : Fin n → ℚ} {h : ℕ} {b w v z : Fin n}
    (bb : P.part b = false) (ww : P.part w = true)
    (vb : P.part v = false) (zw : P.part z = true)
    (bh : level P r b = h) (wh : level P r w = h)
    (first : ∀ x, level P r x = h → f x = initial P r x + (if x = b ∨ x = w then 1 else 0))
    (last : ∀ x, level P r x = h → f x = initial P r x + (if x = v ∨ x = z then 1 else 0)) :
    b = v ∧ w = z := by
  have changed {x} (hx : level P r x = h) (hit : x = b ∨ x = w) : x = v ∨ x = z := by
    by_contra miss
    have eq := (first x hx).symm.trans (last x hx)
    simp [hit,miss] at eq
  have bz : b ≠ z := fun eq => by simp [eq,zw] at bb
  have wv : w ≠ v := fun eq => by simp [eq,vb] at ww
  exact ⟨(changed bh (.inl rfl)).resolve_right bz,(changed wh (.inr rfl)).resolve_left wv⟩

/-- There is at most one old low face on the nonroot side of a missed
repaired band. -/
theorem doubleTop_unique_exception {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {p q : Face G}
    (ph : height P r (corner p) ≤ 6*(j+1)) (qh : height P r (corner q) ≤ 6*(j+1))
    (ps : s p = !s r) (qs : s q = !s r) : p = q := by
  have opp : (!s r) ≠ s r := by cases s r <;> decide
  rcases rep.low_exception P r j s cut with flat|⟨a,b,u,z,fan,arr,h,_,_,only⟩
  · exact False.elim (opp (ps.symm.trans (flat p ph)))
  · by_cases pb : p = b
    · by_cases qb : q = b
      · exact pb.trans qb.symm
      · exact False.elim (opp (qs.symm.trans (only q qh qb)))
    · exact False.elim (opp (ps.symm.trans (only p ph pb)))

/-- At the top band, the actual last increment has the exceptional
face as its lower tip. This follows from the recorded changes on both
of the immediately consecutive integer bands. -/
theorem doubleTop_last_exception {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (top : height P r (corner t) = 6*(j+2))
    {l p old u z} (prefixRep : Repaired P r l p old)
    (fan : Fan P r p u) (arr : Arrival P r p u t z) (actual : f = rhombusPotential old u z) :
    p = q := by
  classical
  have late : 6*(j+1) < height P r (corner t) := by omega
  obtain ⟨m,q',t',u₀,z₀,b,w,q'h,ff,aa,ff',aa',tail,prev,next⟩ :=
    Branch222.repair_consecutive_steps P r rep late
  obtain ⟨m',u₁,z₁,fg,ag,_,before,_,_⟩ := rep.exception_band P r cut qh.le qs
  have hm := aa.unitRise
  have trueLvl := arrival_levels P r ff aa
  have u0l : level P r u₀ = j := by omega
  have z0l : level P r z₀ = j := by omega
  obtain ⟨rfl,rfl⟩ := doubleTop_same_pair P r ff.1 aa.wedge.2.1 fg.1 ag.wedge.2.1 u0l z0l prev before
  have qq : q' = q := by
    by_contra ne
    exact aa.leftNew (other_corners_shared (G.symmetric _ _ ag.across) ag.wedge.1 ag.leftNew aa.wedge.1 ne)
  subst q'
  have ph : height P r (corner p) = 6*(j+1) := by have := arr.unitRise; omega
  have bw := arrival_levels P r ff' aa'
  have bLev : level P r b = j+1 := by omega
  have wLev : level P r w = j+1 := by omega
  have moves (x) (hx : level P r x = j+1) :
      f x = initial P r x + (if x = u ∨ x = z then 1 else 0) := by
    have init := (prefixRep.invariants P r).2.1 x (by rw [ph,hx]; omega)
    have uz : u ≠ z := unequal G (dartOf G arr.across)
    rw [actual,rhombusPotential,init]
    by_cases xu : x = u
    · simp [xu,uz]
    · by_cases xz : x = z <;> simp [xu,xz,uz.symm]
  obtain ⟨rfl,rfl⟩ := doubleTop_same_pair P r ff'.1 aa'.wedge.2.1 fan.1 arr.wedge.2.1 bLev wLev next moves
  by_cases eq : p = q
  · exact eq
  · have high := fan.2.2 q ff'.2.1 (Ne.symm eq)
    omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_unique_exception
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_last_exception
