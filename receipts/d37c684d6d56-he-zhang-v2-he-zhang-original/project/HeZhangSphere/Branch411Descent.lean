import HeZhangSphere.FoldSaddle
import HeZhangSphere.Rhombus

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem external_touch {f : Face G} {x y v : Fin n} (xf : x ∈ f.val)
    (xy : y ∈ G.neighbors x) (yf : y ∉ f.val) (xv : v ∈ G.neighbors x) (vy : v ≠ y) :
    Touch f.val x v := by
  have fm := List.mem_toFinset.mp f.property
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors fm xf
  by_contra no
  have va : v ≠ a := fun h => no (h ▸ ta)
  have vb : v ≠ b := fun h => no (h ▸ tb)
  have ya : y ≠ a := fun h => yf (h ▸ (touch_ends ta).2)
  have yb : y ≠ b := fun h => yf (h ▸ (touch_ends tb).2)
  have nd : [v,y,a,b].Nodup := by simp [vy,va,vb,ya,yb,ab]
  have cap := packing_length _ (G.neighbors x) nd (by simp [xy,xv,touch_adj fm ta,touch_adj fm tb])
  simp [G.cubic] at cap

/-- Heights on both halves of an actual incoming rhombus. In particular
both old spokes at the lower tip are absent, and both at the upper tip
are present. The base has equal levels at its ends. -/
theorem arrival_levels {p q : Face G} {u z : Fin n} (fan : Fan P r p u)
    (hit : Arrival P r p u q z) :
    let h := height P r (corner p) / 6
    level P r u = h ∧ level P r z = h ∧
    (∀ v ∈ G.neighbors u, v ≠ z → level P r v = h) ∧
    (∀ v ∈ G.neighbors z, v ≠ u → level P r v = h + 1) := by
  obtain ⟨zq,wz,zlo,otherHi⟩ := hit.wedge
  have rise := hit.unitRise
  have hm := height_mod P r (corner p)
  simp only [phase] at hm
  have hu := height_of_radius P r fan.2.1
  have uh := fan_black_high P r fan u fan.2.1 fan.1
  have hz := height_of_radius P r zq
  simp [phase,fan.1,wz] at hu hz
  unfold level
  refine ⟨by omega,by omega,?_,?_⟩
  · intro v uv vz
    have t := external_touch fan.2.1 hit.across hit.leftOld uv vz
    have rad := height_of_radius P r (touch_ends t).2
    have hi := fan_neighbor_high P r fan (touch_ends t).2 uv
    simp [phase,P.cross _ _ uv,fan.1] at rad
    omega
  · intro v zv vu
    have t := external_touch zq (G.symmetric _ _ hit.across) hit.leftNew zv vu
    have rad := height_of_radius P r (touch_ends t).2
    have hi := otherHi v t
    simp [phase,P.cross _ _ zv,wz] at rad
    omega

noncomputable def support (f : Fin n → ℚ) := Finset.univ.filter (fun e : Edge G => 0 < load P f e)
noncomputable def initial (x : Fin n) : ℚ := level P r x

private theorem along_edge {x : Fin n} {e : Edge G} (inc : atVertex x e) :
    ∃ y ∈ G.neighbors x, atVertex y e ∧ ∀ f : Fin n → ℚ,
      load P f e = if P.part x then f y - f x else f x - f y := by
  have adj := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at adj
  rcases inc with h|h
  · subst x
    exact ⟨_,adj,Or.inr rfl,fun _ => rfl⟩
  · subst x
    refine ⟨_,G.symmetric _ _ adj,Or.inl rfl,fun f => ?_⟩
    rw [load,P.cross _ _ adj]
    cases P.part (src G e) <;> rfl

/-- A single incoming step can also be applied after all lower bands have
already been repaired. -/
theorem repair_arrival {p q : Face G} {u z : Fin n} (fan : Fan P r p u)
    (hit : Arrival P r p u q z) (f : Fin n → ℚ)
    (above : ∀ x, height P r (corner p)/6 ≤ level P r x → f x = initial P r x)
    (unit : ∀ e, load P f e = 0 ∨ load P f e = 1) :
    (support P (rhombusPotential f u z)).card = (support P f).card ∧
    (∀ x, height P r (corner q)/6 ≤ level P r x →
      rhombusPotential f u z x = initial P r x) ∧
    (∀ e, load P (rhombusPotential f u z) e = 0 ∨ load P (rhombusPotential f u z) e = 1) := by
  obtain ⟨hu,hz,lower,upper⟩ := arrival_levels P r fan hit
  have add {e : Edge G} (a : atVertex u e) (b : ¬atVertex z e) : load P f e = 0 := by
    obtain ⟨y,uy,ye,eq⟩ := along_edge P a
    have hy := lower y uy (fun h => b (h ▸ ye))
    simp [eq f,fan.1,above u (by omega),above y (by omega),initial,hu,hy]
  have drop {e : Edge G} (a : atVertex z e) (b : ¬atVertex u e) : load P f e = 1 := by
    obtain ⟨y,zy,ye,eq⟩ := along_edge P a
    have hy := upper y zy (fun h => b (h ▸ ye))
    simp [eq f,hit.wedge.2.1,above z (by omega),above y (by omega),initial,hz,hy]
  refine ⟨rhombus_card P f hit.across fan.1 hit.wedge.2.1 (fun _ => add) (fun _ => drop),?_,?_⟩
  · intro x hx
    have rise := hit.unitRise
    have xu : x ≠ u := by intro he; subst x; omega
    have xz : x ≠ z := by intro he; subst x; omega
    simpa [rhombusPotential,xu,xz] using above x (by omega)
  · intro e
    rw [rhombus_load P f fan.1 hit.wedge.2.1]
    by_cases a : atVertex u e <;> by_cases b : atVertex z e <;> simp [a,b,add,drop,unit]

/-- The repair records each actual rhombus by its two adjacent primal
centers. Its index is the number of completed moves. -/
inductive Repaired : Nat → Face G → (Fin n → ℚ) → Prop where
  | root : Repaired 0 r (initial P r)
  | extend {k p u q z f} : Repaired k p f → Fan P r p u → Arrival P r p u q z →
      Repaired (k+1) q (rhombusPotential f u z)

theorem Repaired.invariants {k q f} (rep : Repaired P r k q f) :
    (support P f).card = (support P (initial P r)).card ∧
    (∀ x, height P r (corner q)/6 ≤ level P r x → f x = initial P r x) ∧
    ∀ e, load P f e = 0 ∨ load P f e = 1 := by
  induction rep with
  | root =>
    refine ⟨rfl,fun _ _ => rfl,fun e => ?_⟩
    unfold initial
    rw [height_load]
    split <;> simp
  | extend rep fan hit ih =>
    obtain ⟨card,above,unit⟩ := repair_arrival P r fan hit _ ih.2.1 ih.2.2
    exact ⟨card.trans ih.1,above,unit⟩

private theorem step_arrives {p q u b} (s : Follows P r p u q b) (f : Fan P r q b) :
    ∃ z, Arrival P r p u q z := by
  obtain ⟨z,zq,zu,zp,uq,wz,lo,_⟩ := s.witness
  refine ⟨z,⟨⟨zq,wz,lo,?_⟩,zu,zp,uq,s.unitRise⟩⟩
  intro i t
  exact fan_black_high P r f i (touch_ends t).2 (by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),wz])

theorem repair_arm {base k q b} (a : Arm P r base k q b) :
    ∃ f, Repaired P r k q f := by
  induction a with
  | start => exact ⟨_,.root⟩
  | step prev step fan ih =>
    obtain ⟨f,rf⟩ := ih
    obtain ⟨z,arr⟩ := step_arrives P r step fan
    exact ⟨_,rf.extend (prev.fan P r) arr⟩

/-- Every low wedge of an actual saddle admits the full sequence, from
the square source to the saddle. In particular either incoming ray of a
two-wedge saddle permits the whole sequence at unchanged support cost. -/
theorem saddle_wedge_repair {q z} (s : 2 ≤ arity P r q) (w : LowWedge P r q z) :
    ∃ k p u f, Repaired P r k p f ∧ Arrival P r p u q z ∧
      Repaired P r (k+1) q (rhombusPotential f u z) ∧
      (support P (rhombusPotential f u z)).card = (support P (initial P r)).card ∧
      ∀ e, load P (rhombusPotential f u z) e = 0 ∨ load P (rhombusPotential f u z) e = 1 := by
  obtain ⟨_,_,_,k,p,u,arm,arr,_⟩ := saddle_wedge_on_terminal_arm P r s w
  obtain ⟨f,rf⟩ := repair_arm P r arm
  have last := rf.extend (arm.fan P r) arr
  have inv := last.invariants P r
  exact ⟨k,p,u,f,rf,arr,last,inv.1,inv.2.2⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.saddle_wedge_repair
