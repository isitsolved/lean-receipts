import HeZhangSphere.Branch411DoubleCutPort
import HeZhangSphere.Branch411DoubleCutRays

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem follows_arrival {p q : Face G} {u b : Fin n}
    (fan : Fan P r q b) (step : Follows P r p u q b) : ∃ z, Arrival P r p u q z := by
  obtain ⟨z,zq,uz,zp,uq,wz,low,_⟩ := step.witness
  refine ⟨z,⟨⟨zq,wz,low,?_⟩,uz,zp,uq,step.unitRise⟩⟩
  intro v touch
  have black : P.part v = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) touch),wz]
  exact fan_black_high P r fan v (touch_ends touch).2 black

theorem terminal_arms_same_positive_tip {a b k q x y}
    (left : Arm P r a (k+1) q x) (right : Arm P r b (k+1) q y) : a = b := by
  cases left with
  | step l lf lx =>
    cases right with
    | step r' rf ry =>
      obtain ⟨_,la⟩ := follows_arrival P r lx lf
      obtain ⟨_,ra⟩ := follows_arrival P r ry rf
      obtain ⟨ep,eu⟩ := doubleCut_previous_fan_unique P r lx (l.fan P r) (r'.fan P r) la ra
      exact doubleCut_arm_origin_unique P r l (ep.symm ▸ eu.symm ▸ r')

/-- In a continuing hexagon, two rim steps from the outgoing black
centroid reach a black neighbor of the incoming white centroid. -/
theorem terminal_continuing_hex_step {p q : Face G} {u b z x y : Fin n}
    (fan : Fan P r q b) (arrival : Arrival P r p u q z)
    (by' : Touch q.val b y) (yx : Touch q.val y x) (xb : x ≠ b) :
    Touch q.val z x := by
  classical
  have localQ := List.mem_toFinset.mp q.property
  have yq := (touch_ends by').2
  have xq := (touch_ends yx).2
  have wy : P.part y = true := by simp [P.cross _ _ (touch_adj localQ by'),fan.1]
  have bx : P.part x = false := by simp [P.cross _ _ (touch_adj localQ yx),wy]
  have hY := fan_neighbor_high P r fan yq (touch_adj localQ by')
  have yz : y ≠ z := fun eq => (not_lt_of_ge hY.le) (eq ▸ arrival.wedge.2.2.1)
  obtain ⟨d,e,de,td,te⟩ := two_neighbors localQ fan.2.1
  obtain ⟨v,vt,vy⟩ : ∃ v, Touch q.val b v ∧ v ≠ y := by
    by_cases dy : d = y
    · exact ⟨e,te,fun e => de (dy.trans e.symm)⟩
    · exact ⟨d,td,dy⟩
  have vq := (touch_ends vt).2
  have vw : P.part v = true := by simp [P.cross _ _ (touch_adj localQ vt),fan.1]
  have hV := fan_neighbor_high P r fan vq (touch_adj localQ vt)
  have vz : v ≠ z := fun eq => (not_lt_of_ge hV.le) (eq ▸ arrival.wedge.2.2.1)
  have count (x : Fin n) (xq : x ∈ q.val) (xw : P.part x = true) (xz : x ≠ z) : x = y ∨ x = v := by
    by_contra! miss
    have packed := packing_length [x,y,v,z] (q.val.filter P.part)
      (by simp [miss.1,miss.2,xz,vy.symm,yz,vz])
      (by simp [xq,xw,yq,wy,vq,vw,arrival.wedge.1,arrival.wedge.2.1])
    have white := face_whites P q
    have size := (G.facial _ localQ).2
    simp only [List.length_cons,List.length_nil] at packed
    omega
  have hex : q.val.length = 6 := by
    have packed := packing_length [y,v,z] (q.val.filter P.part) (by simp [vy.symm,yz,vz])
      (by simp [yq,wy,vq,vw,arrival.wedge.1,arrival.wedge.2.1])
    have white := face_whites P q
    have size := (G.facial _ localQ).2
    simp only [List.length_cons,List.length_nil] at packed
    omega
  by_contra no
  obtain ⟨g,k,gk,tg,tk⟩ := two_neighbors localQ xq
  obtain ⟨j,tj,jy⟩ : ∃ j, Touch q.val x j ∧ j ≠ y := by
    by_cases gy : g = y
    · exact ⟨k,tk,fun ky => gk (gy.trans ky.symm)⟩
    · exact ⟨g,tg,gy⟩
  have jw : P.part j = true := by simp [P.cross _ _ (touch_adj localQ tj),bx]
  have jz : j ≠ z := fun eq => no (eq ▸ tj.symm)
  have jv : j = v := (count j (touch_ends tj).2 jw jz).resolve_left jy
  exact hex_no_square hex by' yx (jv ▸ tj) vt.symm xb.symm vy.symm

/-- A connector between different source rays can move one band
toward the source while preserving the two-step/one-step positions
at its ends. At the root the two predecessor patches coincide,
forcing an actual square through a source centroid. This conclusion
uses the finite face incidences of the input map. -/
theorem terminal_ribbon_forces_adjacent_square
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {a b k p q u v l m x y z w}
    (origins : a ≠ b)
    (first : Arm P r a k p u) (second : Arm P r b k q v)
    (ahead₁ : Arrival P r p u l z) (ahead₂ : Arrival P r q v m w)
    (link : RibbonPort p x q y)
    (pos₁ : ∃ d, Touch p.val u d ∧ Touch p.val d x ∧ x ≠ u)
    (pos₂ : Touch q.val v y) : Disk.AdjacentSquares G := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have memA {g : Face G} (e : c g = c r) : g.val ∈ A := by
    by_contra no
    by_cases on : g.val ∈ B
    · simp [c,classColor,ra,no,on] at e
    · have bad : (2 : ZMod 3) = 0 := by simpa [c,classColor,ra,no,on] using e
      exact (by decide : (2 : ZMod 3) ≠ 0) bad
  have fanA {g d} (fan : Fan P r g d) : g.val ∈ A := memA (fan_root_color P r c proper fan)
  have arrA {g t d e} (fan : Fan P r g d) (arr : Arrival P r g d t e) : t.val ∈ A :=
    memA (Branch411.arrival_color P r c proper fan arr)
  induction k generalizing p q u v l m x y z w with
  | zero =>
    cases first
    cases second
    exact False.elim (link.2.2.2.1 link.2.1)
  | succ i ih =>
    cases first with
    | @step _ p' u' _ _ preF followF fanF =>
      cases second with
      | @step _ q' v' _ _ preG followG fanG =>
        obtain ⟨inF,arrF⟩ := follows_arrival P r fanF followF
        obtain ⟨inG,arrG⟩ := follows_arrival P r fanG followG
        obtain ⟨mid,um,mx,xu⟩ := pos₁
        have nearF : Touch p.val inF x := terminal_continuing_hex_step P r fanF arrF um mx xu
        have aF := preF.fan P r
        have aG := preG.fan P r
        have faceF := fanA aF
        have faceG := fanA aG
        have pf := fanA fanF
        have qg := fanA fanG
        have exitQ := Branch411.arrival_port P r fanG ahead₂
        have sourceF := Branch411.arrival_port P r aF arrF
        have sourceG := Branch411.arrival_port P r aG arrG
        have highP := doubleCut_arm_height P r (preF.step followF fanF)
        have highQ := doubleCut_arm_height P r (preG.step followG fanG)
        have lowP := doubleCut_arm_height P r preF
        have lowQ := doubleCut_arm_height P r preG
        rcases ribbonPort_triangle part ac bc cc pf faceF qg nearF sourceF.symm link with same|step
        · have bad := congrArg (fun g => height P r (corner g)) same.1
          change height P r (corner p') = height P r (corner q) at bad
          omega
        obtain ⟨d,e,across,toD,toE⟩ := step
        have ev : e ≠ v := by
          rintro rfl
          have bad := ribbonPort_same_owner ac across.symm exitQ faceF (arrA fanG ahead₂)
          have h := congrArg (fun g => height P r (corner g)) bad
          change height P r (corner p') = height P r (corner m) at h
          have rise := ahead₂.unitRise
          omega
        have nearG : Touch q.val inG e :=
          terminal_continuing_hex_step P r fanG arrG pos₂ toE ev
        rcases ribbonPort_triangle part ac bc cc qg faceG faceF nearG sourceG.symm across.symm with same|step
        · obtain ⟨same,small,_,hex,atIn,on⟩ := same
          have index : i = 0 := by
            cases i with
            | zero => rfl
            | succ j => exact False.elim (origins (terminal_arms_same_positive_tip P r preF (same ▸ preG)))
          subst i
          cases preG
          exact ⟨small,r,b,fun eq => arrG.leftOld (eq ▸ atIn),hex,sq,on,aG.2.1⟩
        obtain ⟨uG,uF,across',nG,nF⟩ := step
        have no : uF ≠ u' := by
          rintro rfl
          have same := ribbonPort_same_owner ac across'.symm sourceF faceG pf
          have h := congrArg (fun g => height P r (corner g)) same
          change height P r (corner q') = height P r (corner p) at h
          omega
        exact ih preF preG arrF arrG across'.symm ⟨d,toD,nF,no⟩ nG

#print axioms terminal_continuing_hex_step
#print axioms terminal_ribbon_forces_adjacent_square

end HeZhang.FacialMap.Sphere.Branch222
