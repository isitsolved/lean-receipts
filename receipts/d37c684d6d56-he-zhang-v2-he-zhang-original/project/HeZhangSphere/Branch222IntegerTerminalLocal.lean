import HeZhangSphere.Branch222IntegerTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Below the final face, the actual repair records the step in every
band and at a noninitial band it records the immediately preceding
arrival into that step's lower face. -/
theorem repair_consecutive_steps {k t f} (rep : Repaired P r k t f) {j : ℕ}
    (late : 6*(j+1) < height P r (corner t)) :
    ∃ (p q t' : Face G) (u z b w : Fin n), height P r (corner q) = 6*(j+1) ∧
      Fan P r p u ∧ Arrival P r p u q z ∧ Fan P r q b ∧ Arrival P r q b t' w ∧
      (height P r (corner t) = 6*(j+2) → t' = t) ∧
      (∀ x, level P r x = j → f x = Branch411.initial P r x +
        (if x = u ∨ x = z then 1 else 0)) ∧
      (∀ x, level P r x = j+1 → f x = Branch411.initial P r x +
        (if x = b ∨ x = w then 1 else 0)) := by
  induction rep with
  | root => simp [root_height] at late
  | @extend k q' b' t w' f' rep fan arr ih =>
    have rise := arr.unitRise
    have mod_q := height_mod P r (corner q')
    simp only [phase] at mod_q
    have loc := arrival_levels P r fan arr
    by_cases below : 6*(j+1) < height P r (corner q')
    · obtain ⟨p,q,v,u,z,b,w,qh,fa,a,fb,ab,_,prev,next⟩ := ih below
      have pos : j+1 < height P r (corner q')/6 := by omega
      have holds {x} (hx : level P r x ≤ j+1) :
          rhombusPotential f' b' w' x = f' x := by
        have nb : x ≠ b' := fun e => by rw [e,loc.1] at hx; omega
        have nw : x ≠ w' := fun e => by rw [e,loc.2.1] at hx; omega
        simp [rhombusPotential,nb,nw]
      exact ⟨p,q,v,u,z,b,w,qh,fa,a,fb,ab,fun h => by omega,
        fun x hx => (holds (by omega)).trans (prev x hx),
        fun x hx => (holds hx.le).trans (next x hx)⟩
    · have qh : height P r (corner q') = 6*(j+1) := by omega
      have nb : level P r b' = j+1 := by rw [loc.1,qh]; omega
      have nw : level P r w' = j+1 := by rw [loc.2.1,qh]; omega
      have old {x} (hx : level P r x = j) : rhombusPotential f' b' w' x = f' x := by
        have db : x ≠ b' := fun e => by rw [e,nb] at hx; omega
        have dw : x ≠ w' := fun e => by rw [e,nw] at hx; omega
        simp [rhombusPotential,db,dw]
      have next (x) (hx : level P r x = j+1) :
          rhombusPotential f' b' w' x = Branch411.initial P r x +
            (if x = b' ∨ x = w' then 1 else 0) := by
        have init := (rep.invariants P r).2.1 x (by rw [qh,hx]; omega)
        have bw : b' ≠ w' := unequal G (dartOf G arr.across)
        unfold rhombusPotential
        rw [init]
        by_cases a : x = b'
        · have n : x ≠ w' := fun e => bw (a.symm.trans e)
          simp [a,n,bw]
        · by_cases b : x = w' <;> simp [a,b,bw.symm]
      cases rep with
      | root => simp [root_height] at qh
      | @extend k' p u q' z f'' pref fa ar =>
        have il := arrival_levels P r fa ar
        have rise' := ar.unitRise
        have ph : height P r (corner p) = 6*j := by omega
        have prev (x) (hx : level P r x = j) :
            rhombusPotential f'' u z x = Branch411.initial P r x +
              (if x = u ∨ x = z then 1 else 0) := by
          have init := (pref.invariants P r).2.1 x (by rw [ph,hx]; omega)
          have uz : u ≠ z := unequal G (dartOf G ar.across)
          unfold rhombusPotential
          rw [init]
          by_cases a : x = u
          · have n : x ≠ z := fun e => uz (a.symm.trans e)
            simp [a,n,uz]
          · by_cases b : x = z <;> simp [a,b,uz.symm]
        exact ⟨p,q',t,u,z,b',w',qh,fa,ar,fan,arr,fun _ => rfl,
          fun x hx => (old hx).trans (prev x hx), next⟩

/-- An exceptional low face below the end of the repair contains the
pure black centroid raised by the very next repair. The selected next
arrival and its raised white centroid belong to the actual repair. -/
theorem exceptional_tip_next {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t)) :
    ∃ (v : Face G) (b w : Fin n), Fan P r q b ∧ Arrival P r q b v w ∧
      Strict s (!s r) b ∧ Strict s (!s r) w ∧
      (height P r (corner t) = 6*(j+2) → v = t) := by
  obtain ⟨p,q',v,u,z,b,w,hq,fan,arr,fa,ar,last,prev,nxt⟩ := repair_consecutive_steps P r rep late
  have qr : q ≠ r := by rintro rfl; simp [root_height] at qh
  obtain ⟨x,xq,lo⟩ := lower_incident_center P r qr
  have atLeast {y : Fin n} (inc : y ∈ q.val) : (j : ℚ)+1 ≤ f y := by
    by_contra! tiny
    have same := (rep.low_shore P r j s cut y tiny q inc).symm.trans opp
    cases c : s r <;> simp [c] at same
  have qLow {y : Fin n} (inc : y ∈ q.val) : j ≤ level P r y := by
    have ge := atLeast inc
    rcases rep.range P r y with h|h <;> unfold Branch411.initial at h <;>
      have cast : (j : ℚ) ≤ level P r y := by linarith
    all_goals exact_mod_cast cast
  have xj : level P r x = j := by
    have lb := qLow xq
    unfold level at *
    omega
  have rootU : Strict s (s r) u := by
    intro g ug
    obtain ⟨y,tp,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
      (List.mem_toFinset.mp g.property) fan.2.1 ug
    have adj := touch_adj (List.mem_toFinset.mp p.property) tp
    have yu : y ≠ u := (unequal G (dartOf G adj)).symm
    have yz : y ≠ z := fun e => arr.leftOld (e ▸ (touch_ends tp).2)
    have loc := arrival_levels P r fan arr
    have yj : level P r y = j := by have v := loc.2.2.1 _ adj yz; have rise := arr.unitRise; omega
    have fix : f y = Branch411.initial P r y := by simpa [yu,yz] using prev y yj
    exact rep.low_shore P r j s cut y (by rw [fix,Branch411.initial,yj]; linarith) g (touch_ends tg).2
  have xu : x ≠ u := by
    rintro rfl
    have same := (rootU q xq).symm.trans opp
    cases c : s r <;> simp [c] at same
  have xz : x = z := by
    by_contra nz
    have fix : f x = Branch411.initial P r x := by simpa [xu,nz] using prev x xj
    have ge := atLeast xq
    rw [fix,Branch411.initial,xj] at ge
    linarith
  subst x
  have qq : q = q' := by
    by_contra ne
    have side := rootU q (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew xq ne)
    have same := side.symm.trans opp
    cases c : s r <;> simp [c] at same
  subst q'
  have lv := arrival_levels P r fa ar
  have bj : level P r b = j+1 := by rw [lv.1,qh]; omega
  have wj : level P r w = j+1 := by rw [lv.2.1,qh]; omega
  have upB : (j : ℚ)+1 < f b := by rw [nxt b bj]; simp [Branch411.initial,bj]
  have upW : (j : ℚ)+1 < f w := by rw [nxt w wj]; simp [Branch411.initial,wj]
  let mask (v : Fin n) : ℕ := if f v = (j : ℚ)+1 then 1 else 0
  have bd : BoundaryAt s mask 1 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have pureB : Strict s (!s r) b := opp ▸ strict_off_level bd (by simp [mask,upB.ne']) fa.2.1
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces ar.across
  have pureW : Strict s (!s r) w := pureB g bg ▸ strict_off_level bd (by simp [mask,upW.ne']) wg
  exact ⟨v,b,w,fa,ar,pureB,pureW,last⟩

#print axioms repair_consecutive_steps
#print axioms exceptional_tip_next

end HeZhang.FacialMap.Sphere.Branch222
