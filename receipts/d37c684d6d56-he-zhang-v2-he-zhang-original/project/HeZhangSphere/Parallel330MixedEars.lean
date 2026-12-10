import HeZhangSphere.Branch330FractionalCut
import HeZhangSphere.Branch600Bands
import HeZhangSphere.Branch330ThirdSplit

namespace HeZhang.FacialMap.Sphere.Branch330
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An integer saddle consumes a root ray before its own integer band.
The same origin witnesses the actual terminal event. -/
theorem integer_ray_stop {q : Face G} (saddle : 2 ≤ arity P r q) :
    ∃ d ∈ r.val, P.part d = false ∧ StopsAt P r d (corner q) ∧
      ∀ k ≥ height P r (corner q)/6, ∀ p b, ¬ Arm P r d k p b := by
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r saddle
  obtain ⟨d,dr,db,j,p,b,arm,arr,_⟩ := saddle_wedge_on_terminal_arm P r saddle wedge
  have stop : Stop P r p b (corner q) := .integer arr saddle
  have hq : height P r (corner q)/6 = j+1 := by
    have rise := arr.unitRise
    have prev := arm_height P r arm
    omega
  refine ⟨d,dr,db,⟨j,p,b,arm,stop⟩,fun k hk g v live => ?_⟩
  have limit := stopped_arm_max_index P r arm stop live
  omega

theorem integer_ended_ray {q : Face G} (saddle : 2 ≤ arity P r q) :
    EndedRay P r (height P r (corner q)/6) := by
  obtain ⟨d,dr,db,_,dead⟩ := integer_ray_stop P r saddle
  exact ⟨d,dr,db,fun k hk p b => dead k hk.le p b,
    fun p b live => False.elim (dead _ le_rfl p b live)⟩

/-- A fractional stop excludes exposed ears from its own ray, including
at its integer band. At the two-thirds stop the opposite face blocks
the final white center from being exposed. -/
theorem fractional_ray_stop {w : Fin n} (frac : Critical P r (center w)) :
    ∃ d ∈ r.val, P.part d = false ∧ StopsAt P r d (center w) ∧
      ∀ k ≥ level P r w, ∀ p b, Arm P r d k p b →
        ∀ x ∈ G.neighbors b, x ∉ p.val →
          ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) ≤ 6*k := by
  rcases frac with ⟨q,h⟩|⟨q,b,t,h⟩
  · obtain ⟨d,z,dr,db,_,j,p,b,arm,arr,_⟩ := third_terminal P r h
    have stop : Stop P r p b (center w) := .third arr h
    have wk : level P r w = j+1 := by
      have a := arm_height P r arm
      have rise := arr.unitRise
      obtain ⟨x,_,_,tx,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
      have wh := (third_side_high P r h tx).1
      unfold level
      omega
    refine ⟨d,dr,db,⟨j,p,b,arm,stop⟩,fun k hk p' b' live => ?_⟩
    have limit := stopped_arm_max_index P r arm stop live
    exact False.elim (by omega)
  · obtain ⟨d,j,arm,qh,wh⟩ := two_thirds_trace P r h
    have root := arm.base_fan P r
    have stop : Stop P r q b (center w) := .twoThirds h
    have wk : level P r w = j := by unfold level; omega
    refine ⟨d,root.2.1,root.1,⟨j,q,b,arm,stop⟩,fun k hk p' b' live x xb xp => ?_⟩
    have limit := stopped_arm_max_index P r arm stop live
    obtain rfl : k = j := by omega
    obtain ⟨rfl,rfl⟩ := arm.deterministic P r live
    obtain rfl := next_white_unique h.fan.2.1 h.across xb h.outside xp
    exact ⟨t,h.opposite,h.low.trans_le qh.le⟩

/-- At and above both mixed saddles there are no ordinary white ears.
The two terminal events use different root rays. -/
theorem mixed_ordinary_ears_empty {q : Face G} {w : Fin n}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r q) (frac : Critical P r (center w))
    (s : Face G → Bool) {k : ℕ}
    (aboveInt : height P r (corner q)/6 ≤ k) (aboveFrac : level P r w ≤ k) :
    Branch411.ordinaryEars P r s k = ∅ := by
  classical
  obtain ⟨d,dr,db,ds,dead⟩ := integer_ray_stop P r saddle
  obtain ⟨e,er,eb,es,low⟩ := fractional_ray_stop P r frac
  have de : d ≠ e := by
    rintro rfl
    cases single_stop P r ds es
  apply Finset.eq_empty_of_forall_not_mem
  intro x hx
  obtain ⟨p,b,fan,ph,xb,xp⟩ := Branch411.ordinary_ear_fan P r hx
  obtain ⟨v,j,arm,h⟩ := every_fan_on_arm P r fan
  have eq : j = k := by omega
  subst j
  by_cases vd : v = d
  · exact dead k aboveInt p b (vd ▸ arm)
  by_cases ve : v = e
  · obtain ⟨g,xg,gh⟩ := low k aboveFrac p b (ve ▸ arm) x xb xp
    exact (not_lt_of_ge gh) ((Finset.mem_filter.mp hx).2 g xg)
  let roots := r.val.filter (fun x => !P.part x)
  have len : roots.length = 2 := by
    have total := (List.filter_append_perm P.part r.val).length_eq
    have white := face_whites P r
    simp only [List.length_append] at total
    unfold roots
    omega
  have root := arm.base_fan P r
  have member {v} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ roots := by
    simp [roots,vr,vb]
  have cap := packing_length [v,d,e] roots (by simp [vd,ve,de])
    (by simp [member root.2.1 root.1,member dr db,member er eb])
  simp [len] at cap

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_ray_stop
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_ended_ray
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_ray_stop
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_ordinary_ears_empty
