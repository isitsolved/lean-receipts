import HeZhangSphere.Branch222IntegerJoin
import HeZhangSphere.Branch600Bands

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The ordered splice retains every edge incident to an unused peak.
The first-band disjointness argument follows Branch222.join_ordered. -/
theorem join_landing {q t p : Face G} {k f b w} (rep : Repaired P r k q f)
    (land : Lands P r t b (.integer p w)) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qt : q ≠ t) (order : height P r (corner q) ≤ height P r (corner t)) :
    ∃ F, Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      (∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) + (if g = p then 1 else 0) -
        (if g = q then 1 else 0) - (if g = t then 1 else 0)) ∧
      (∀ x, ∃ m : ℕ, F x = (m : ℚ)) ∧
      ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) →
        ∀ g : Face G, g ≠ r → g ≠ p → c g = c r → arity P r g = 0 →
        ∀ x ∈ g.val, ∀ e : Edge G, atVertex x e → load P F e = load P (initial P r) e := by
  obtain ⟨h,push,hist⟩ := land.localized_record P r
  have bh := push.binary
  have ch := push.size
  have below := push.low
  have occ := push.occ
  have front (x y : Fin n) (adj : y ∈ G.neighbors x) (jump : level P r x + 1 = level P r y)
      (ly : level P r y = height P r (corner t)/6) (diff : h y ≠ initial P r y) : y ∈ t.val := by
    obtain ⟨u,v,B,W,tr,step,whereY,_,_⟩ := hist y diff
    obtain ⟨lb,lw,_⟩ := step.band P r
    have le := tr.height_le P r
    have tm := height_mod P r (corner t)
    have um := height_mod P r (corner u)
    simp [phase] at tm um
    rcases whereY with rfl|rfl
    · have same := (tr.at_start P r (by omega)).1
      simpa [same] using step.start.onFace
    · have xb : x ≠ B := by rintro rfl; omega
      have := step.whiteLegs _ (G.symmetric _ _ adj) xb
      omega
  obtain ⟨cf,above,bf⟩ := rep.invariants P r
  let old := initial P r
  have disjoint {x y} (adj : y ∈ G.neighbors x) (mx : f x ≠ old x) (my : h y ≠ old y) : False := by
    have lx : level P r x < height P r (corner q)/6 := lt_of_not_ge (fun hi => mx (above _ hi))
    have ly : height P r (corner t)/6 ≤ level P r y := le_of_not_gt (fun lo => my (below _ lo))
    have near : level P r y ≤ level P r x + 1 := by
      cases col : P.part x
      · have := level_step r adj col; omega
      · have col' : P.part y = false := by simp [P.cross _ _ adj,col]
        have := level_step r (G.symmetric _ _ adj) col'; omega
    have yq := Branch222.descent_front P r rep adj (by omega) (by omega) mx
    have yt := front x y adj (by omega) (by omega) my
    obtain ⟨c,proper⟩ := face_three_color G
    exact qt (around_distinct G c proper yq yt ((saddle_root_color P r c proper qs).trans (saddle_root_color P r c proper ts).symm))
  have same {x} (mx : f x ≠ old x) : h x = old x := below _ (by
    have := lt_of_not_ge (fun hi => mx (above _ hi)); omega)
  have bin : Binary P (Branch222.combine old f h) := by
    intro e
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rw [Branch222.combine_load]
    by_cases a : f (src G e) = old (src G e) ∧ f (dst G e) = old (dst G e)
    · have z : load P f e = load P old e := by simp only [load,a.1,a.2]
      rcases bh e with l|l <;> simp [z,l]
    · have ends : h (src G e) = old (src G e) ∧ h (dst G e) = old (dst G e) := by
        by_cases s : f (src G e) = old (src G e)
        · have d : f (dst G e) ≠ old (dst G e) := fun eq => a ⟨s,eq⟩
          exact ⟨Classical.byContradiction (disjoint (G.symmetric _ _ adj) d),same d⟩
        · exact ⟨same s,Classical.byContradiction (disjoint adj s)⟩
      have z : load P h e = load P old e := by simp only [load,ends.1,ends.2]
      rcases bf e with l|l <;> simp [z,l]
  have init : Binary P old := by intro e; unfold old initial; rw [height_load]; split <;> simp
  refine ⟨_,bin,Branch222.combine_card P init bf bh bin cf ch,?_,?_,?_⟩
  · intro g
    rw [Branch222.combine_occupancy,Branch222.repaired_occupancy P r rep,occ,show occupancyQ P old g = _ from initial_occ P r g]
    ring
  · intro x
    by_cases moved : f x ≠ old x
    · have hx := same moved
      have val : Branch222.combine old f h x = f x := by simp [Branch222.combine,hx]
      rw [val]
      rcases rep.range P r x with e|e
      · exact ⟨level P r x,e⟩
      · exact ⟨level P r x+1,by simpa [initial] using e⟩
    have val : Branch222.combine old f h x = h x := by simp [Branch222.combine,not_not.mp moved]
    rw [val]
    by_cases m : h x = old x
    · exact ⟨level P r x,m⟩
    obtain ⟨u,v,B,W,tr,step,bw,fb,fw⟩ := hist x m
    obtain ⟨_,_,small⟩ := lower_incident_center P r (tr.not_root P r)
    obtain ⟨lb,lw,_⟩ := step.band P r
    have modH := height_mod P r (corner u)
    simp only [phase] at modH
    have pos : 1 ≤ level P r x := by rcases bw with e|e <;> rw [e] <;> omega
    refine ⟨level P r x - 1,?_⟩
    rw [Nat.cast_sub pos]
    rcases bw with rfl|rfl
    · exact fb
    · exact fw
  · intro c proper g gr gp col zero x xg e inc
    have lower := rep.star_at_peak P r c proper gr col zero xg inc
    have upper : load P h e = load P old e := by
      apply Classical.byContradiction
      intro d
      obtain ⟨u,ue,owner⟩ := push.edge e d
      have ends := side_contains ue
      have xu : x ∈ u.val := inc.elim (fun eq => eq ▸ ends.1) (fun eq => eq ▸ ends.2)
      rcases owner with eq|⟨b,tr'⟩
      · subst u
        exact gp (around_distinct G c proper xg xu (col.trans (land.integer_data P r c proper).2.2.symm))
      · have eg := around_distinct G c proper xg xu (col.trans (tr'.color P r c proper).symm)
        exact (tr'.occupied P r) (eg ▸ zero)
    rw [Branch222.combine_load,upper]
    change load P f e + load P old e - load P old e = _
    simpa using lower

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.join_landing
