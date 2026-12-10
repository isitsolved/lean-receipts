import HeZhangSphere.Split222SimultaneousWidth
import HeZhangSphere.Branch330IntegerLowCharge

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
open Branch330 (highComponent highComponent_iff highComponent_of_step)
open private Branch330.height_level_high_iff Branch330.stable_component_rim
  from HeZhangSphere.Branch330IntegerLowCharge
open private Branch222.along_rim from HeZhangSphere.Branch222RimPath
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Perimeters of two different old high components both contribute
to the perimeter of a closed old high shore that contains them. -/
theorem split_component_perimeters {L : ℕ} {a d : Fin n} {R : Fin n → Bool}
    (high : ∀ x, R x = true → L ≤ level P r x)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → L ≤ level P r y → R y = true)
    (ha : R a = true) (hd : R d = true)
    (apart : highComponent P r L a d = false) :
    boundaryLength (G := G) (highComponent P r L a) +
      boundaryLength (G := G) (highComponent P r L d) ≤ boundaryLength (G := G) R := by
  classical
  let A := highComponent P r L a
  let B := highComponent P r L d
  let T := fun x => R x && !A x && !B x
  have aHi {x} (h : A x = true) := ((highComponent_iff P r).mp h).1
  have dHi {x} (h : B x = true) := ((highComponent_iff P r).mp h).1
  have follow {x y} (hx : R x = true)
      (path : PrimalPath (G := G) (fun z => L ≤ level P r z) x y) : R y = true := by
    induction path with
    | refl => exact hx
    | tail _ step ih => exact closed _ _ ih step.1 step.2.2
  have aIn {x} (h : A x = true) := follow ha ((highComponent_iff P r).mp h).2
  have dIn {x} (h : B x = true) := follow hd ((highComponent_iff P r).mp h).2
  have separate {x} (ax : A x = true) (dx : B x = true) : False := by
    have path := ((highComponent_iff P r).mp dx).2
    have back : PrimalPath (G := G) (fun z => L ≤ level P r z) x d := by
      apply Relation.ReflTransGen.symmetric ?_ path
      intro i j e
      exact ⟨G.symmetric _ _ e.1,e.2.2,e.2.1⟩
    have hit := (highComponent_iff P r).mpr
      ⟨high d hd,((highComponent_iff P r).mp ax).2.trans back⟩
    rw [apart] at hit
    contradiction
  have tHi {x} (hit : T x = true) : L ≤ level P r x := by
    have flags : R x = true ∧ A x = false ∧ B x = false := by simpa [T,and_assoc] using hit
    exact high x flags.1
  have tClosed (x y) (hx : T x = true) (adj : y ∈ G.neighbors x) (up : L ≤ level P r y) :
      T y = true := by
    have flags : R x = true ∧ A x = false ∧ B x = false := by simpa [T,and_assoc] using hx
    have ry := closed x y flags.1 adj up
    have out {z : Fin n} (hx : highComponent P r L z x = false) :
        highComponent P r L z y = false := by
      apply Bool.eq_false_iff.mpr
      intro hy
      have bad := highComponent_of_step P r hy (G.symmetric _ _ adj) (tHi (x := x) (by
        simp [T,flags.1,flags.2.1,flags.2.2]))
      rw [hx] at bad
      contradiction
    have ay : A y = false := out (z := a) flags.2.1
    have by' : B y = false := out (z := d) flags.2.2
    simp [T,ry,ay,by']
  have massA := component_mass P r L A (fun _ => aHi)
    (fun _ _ => highComponent_of_step P r)
  have massB := component_mass P r L B (fun _ => dHi)
    (fun _ _ => highComponent_of_step P r)
  have massT := component_mass P r L T (fun _ => tHi) tClosed
  have massR := component_mass P r L R high closed
  have point (x : Fin n) :
      (if R x then spin P x else 0) =
        (if A x then spin P x else 0) + (if B x then spin P x else 0) +
        (if T x then spin P x else 0) := by
    cases ax : A x <;> cases bx : B x
    · simp [T,ax,bx]
    · simp [T,ax,bx,dIn bx]
    · simp [T,ax,bx,aIn ax]
    · exact (separate ax bx).elim
  simp_rw [point,Finset.sum_add_distrib] at massR
  change 3 * (∑ x : Fin n, if A x then spin P x else 0) = _ at massA
  change 3 * (∑ x : Fin n, if B x then spin P x else 0) = _ at massB
  change 3 * (∑ x : Fin n, if T x then spin P x else 0) = _ at massT
  change boundaryLength (G := G) A + boundaryLength (G := G) B ≤ _
  omega

/-- A nine-edge restored shore containing the integer-peak component
and a different high component forces their two perimeters to be six
and three respectively. -/
theorem split_component_six_three {L : ℕ} {g : Face G} {a d : Fin n} {R : Fin n → Bool}
    (pos : 0 < L) (peak : 6*L < height P r (corner g)) (ag : a ∈ g.val)
    (noThree : ¬∃ Q : Fin n → Bool, boundaryLength (G := G) Q = 3 ∧
      largeShore Q ∧ largeShore (fun v => !Q v))
    (high : ∀ x, R x = true → L ≤ level P r x)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → L ≤ level P r y → R y = true)
    (ha : R a = true) (hd : R d = true) (apart : highComponent P r L a d = false)
    (width : boundaryLength (G := G) R ≤ 9) :
    boundaryLength (G := G) (highComponent P r L a) = 6 ∧
      boundaryLength (G := G) (highComponent P r L d) = 3 := by
  have common := Branch330.high_component_width_ge_six P r pos peak ag noThree
  have out : highComponent P r L d a = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have path := ((highComponent_iff P r).mp hit).2
    have back : PrimalPath (G := G) (fun z => L ≤ level P r z) a d := by
      apply Relation.ReflTransGen.symmetric ?_ path
      intro i j e
      exact ⟨G.symmetric _ _ e.1,e.2.2,e.2.1⟩
    have impossible := (highComponent_iff P r).mpr ⟨high d hd,back⟩
    rw [apart] at impossible
    contradiction
  have side := at_least_three_crossings (G := G) (highComponent P r L d)
    ⟨d,(highComponent_iff P r).mpr ⟨high d hd,.refl⟩⟩ ⟨a,out⟩
  have sum := split_component_perimeters P r high closed ha hd apart
  omega

/-- An original ascending track stays in the high component of its
starting black gate, including all the white tips of its moves. -/
theorem integer_track_high_path {q p : Face G} {b u : Fin n} {L : ℕ}
    (qH : height P r (corner q) = 6*L) (track : Track P r q b p u) :
    L ≤ level P r u ∧ PrimalPath (G := G) (fun x => L ≤ level P r x) b u := by
  induction track with
  | start _ wedge =>
    exact ⟨(Branch330.height_level_high_iff P r L b).mp (qH ▸ wedge.high),.refl⟩
  | @step prev next old w new tr move wedge ih =>
    have nextHigh : 6*L < height P r (corner next) := by
      have monotone := tr.height_le P r
      have rise := move.rise
      omega
    have wl := Branch330.stable_component_rim P r nextHigh move.target
    have ul := Branch330.stable_component_rim P r nextHigh wedge.onFace
    exact ⟨ul,(ih.2.tail ⟨move.across,ih.1,wl⟩).trans
      (Branch222.along_rim (fun _ mem => Branch330.stable_component_rim P r nextHigh mem)
        move.target wedge.onFace)⟩

/-- A gate whose track lands at an integer peak is in the original
high component of every centroid on the peak face. This gives a common
component for the two same-height integer landings. -/
theorem integer_landing_common_component {q g : Face G} {b w : Fin n} {L : ℕ}
    (qH : height P r (corner q) = 6*L) (land : Lands P r q b (.integer g w))
    {a : Fin n} (ag : a ∈ g.val) :
    6*L < height P r (corner g) ∧ highComponent P r L b a = true := by
  cases land with
  | integer tr move _ =>
    have nextHigh : 6*L < height P r (corner g) := by
      have monotone := tr.height_le P r
      have rise := move.rise
      omega
    obtain ⟨old,path⟩ := integer_track_high_path P r qH tr
    have wl := Branch330.stable_component_rim P r nextHigh move.target
    exact ⟨nextHigh,(highComponent_iff P r).mpr
      ⟨Branch330.stable_component_rim P r nextHigh ag,
        (path.tail ⟨move.across,old,wl⟩).trans
          (Branch222.along_rim (fun _ mem => Branch330.stable_component_rim P r nextHigh mem)
            move.target ag)⟩⟩

/-- A three-edge high component consists of a single centroid once
nontrivial three-edge cuts are excluded. -/
theorem split_three_component_singleton {L : ℕ} {d : Fin n}
    (pos : 0 < L) (dh : L ≤ level P r d)
    (width : boundaryLength (G := G) (highComponent P r L d) = 3)
    (noThree : ¬∃ Q : Fin n → Bool, boundaryLength (G := G) Q = 3 ∧
      largeShore Q ∧ largeShore (fun v => !Q v)) :
    ∀ x, highComponent P r L d x = true ↔ x = d := by
  let R := highComponent P r L d
  have on : R d = true := (highComponent_iff P r).mpr ⟨dh,.refl⟩
  obtain ⟨z,zr⟩ := List.exists_mem_of_length_pos (l := r.val) (by
    have := (G.facial _ (List.mem_toFinset.mp r.property)).2
    omega)
  obtain ⟨w,_,_,tw,_⟩ := two_neighbors (List.mem_toFinset.mp r.property) zr
  have zw : z ≠ w := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp r.property) tw))
  have low {x : Fin n} (xr : x ∈ r.val) : R x = false := by
    apply Bool.eq_false_iff.mpr
    intro hi
    have up := (Branch330.height_level_high_iff P r L x).mpr ((highComponent_iff P r).mp hi).1
    have ht := incident_height (P := P) xr
    cases col : P.part x <;> simp [phase,col] at ht <;> omega
  have outside : largeShore (fun x => !R x) :=
    ⟨z,w,by simp [low zr],by simp [low (touch_ends tw).2],zw⟩
  intro x
  constructor
  · intro hit
    by_contra xd
    exact noThree ⟨R,width,⟨x,d,hit,on,xd⟩,outside⟩
  · rintro rfl
    exact on

#print axioms split_component_perimeters
#print axioms split_component_six_three
#print axioms integer_track_high_path
#print axioms integer_landing_common_component
#print axioms split_three_component_singleton
end HeZhang.FacialMap.Sphere.Branch222
