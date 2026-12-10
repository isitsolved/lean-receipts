import HeZhangSphere.Takeover330CompleteLastExit

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private incident_to_other from HeZhangSphere.Branch330MainPathRhombus
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Both source rays have their last fan immediately below the double
saddle. Every actual fan at that height is one of these predecessors. -/
theorem last_lower_fan_reaches_saddle
    (sq : r.val.length = 4) {h : ℕ} (positive : 0 < h)
    (heightT : height P r (corner t) = 6*(h+1))
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {a : Face G} {b : Fin n} (fan : Fan P r a b) (ah : height P r (corner a) = 6*h) :
    ∃ v, Arrival P r a b t v := by
  obtain ⟨u,p,uFan,uArr⟩ := low_wedge_predecessor P r xW
  obtain ⟨z,l,zFan,zArr⟩ := low_wedge_predecessor P r yW
  have different : u ≠ z :=
    Branch411.distinct_low_tips P r (by omega) uFan zFan uArr zArr xy
  have uh : height P r (corner u) = 6*h := by have := uArr.unitRise; omega
  have zh : height P r (corner z) = 6*h := by have := zArr.unitRise; omega
  obtain ⟨f,g,arms⟩ := square_root_two_fans P r sq h
  have transfer {c : Face G} {k v : Fin n}
      (eq : a = c ∧ b = k) (arr : Arrival P r c k t v) : ∃ v, Arrival P r a b t v :=
    ⟨v,eq.1.symm ▸ (eq.2.symm ▸ arr)⟩
  rcases arms u p uFan uh with ua|ua <;> rcases arms z l zFan zh with za|za
  · exact (different (ua.deterministic P r za).1).elim
  · exact (arms a b fan ah).elim
      (fun path => transfer (path.deterministic P r ua) uArr)
      (fun path => transfer (path.deterministic P r za) zArr)
  · exact (arms a b fan ah).elim
      (fun path => transfer (path.deterministic P r za) zArr)
      (fun path => transfer (path.deterministic P r ua) uArr)
  · exact (different (ua.deterministic P r za).1).elim

/-- If a cutoff white has two higher incident corners, those corners
share a centroid strictly above the saddle. A lower separating edge
would produce a full ear despite the given lower incident corner. -/
theorem last_lower_white_two_higher_share_high
    (sq : r.val.length = 4) {h : ℕ} (positive : 0 < h)
    (heightT : height P r (corner t) = 6*(h+1))
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {a q z : Face G} {w : Fin n} (wa : w ∈ a.val) (wq : w ∈ q.val) (wz : w ∈ z.val)
    (white : P.part w = true) (ah : height P r (corner a) = 6*h)
    (qh : height P r (corner q) = height P r (corner t))
    (zh : height P r (corner z) = height P r (corner t)) (qz : q ≠ z) :
    ∃ v ∈ q.val, v ∈ z.val ∧ height P r (corner t) < height P r (center v) := by
  obtain ⟨e,we,sidesEq⟩ := incident_dual_edge wq wz qz
  obtain ⟨v,adj,ends⟩ := incident_to_other we
  have atV : atVertex v e := ends.elim (fun p => .inr p.2) (fun p => .inl p.1)
  have on (p : Face G) (pe : p ∈ sides e) : v ∈ p.val :=
    atV.elim (fun eq => eq ▸ (side_contains pe).1) (fun eq => eq ▸ (side_contains pe).2)
  have vq := on q (by rw [sidesEq]; simp)
  have vz := on z (by rw [sidesEq]; simp)
  have black : P.part v = false := by simp [P.cross _ _ adj,white]
  refine ⟨v,vq,vz,?_⟩
  apply Nat.lt_of_not_ge
  intro low
  obtain ⟨p,vp,ph⟩ := black_has_low_corner P r black
  have rad := height_of_radius P r vq
  simp [phase,black,qh,heightT] at rad
  have pH : height P r (corner p) = 6*h := by omega
  have pq : p ≠ q := by intro eq; rw [eq,qh] at pH; omega
  have pz : p ≠ z := by intro eq; rw [eq,zh] at pH; omega
  have fan : Fan P r p v := by
    refine ⟨black,vp,?_⟩
    intro d vd dp
    rcases triangle_faces vp vq vz pq pz qz vd with e|e|e
    · exact (dp e).elim
    · rw [e,qh,heightT,pH]; omega
    · rw [e,zh,heightT,pH]; omega
  have exterior : w ∉ p.val := by
    intro wp
    have touch := Disk.facial_induced adj wp vp
    have on : p ∈ sides e := by
      rcases ends with ⟨a,b⟩|⟨a,b⟩
      · apply Disk.touch_has_side
        rwa [a,b]
      · apply Disk.touch_has_side
        rw [a,b]
        exact touch.symm
    rw [sidesEq] at on
    simp [pq,pz] at on
  obtain ⟨j,arr⟩ := last_lower_fan_reaches_saddle sq positive heightT xy xW yW fan pH
  have eq := next_white_unique vp (G.symmetric _ _ adj) arr.across exterior arr.leftOld
  have ear := full_ear_of_low_wedge heightT arr.wedge
  have clash := ear.2.2 a (eq ▸ wa)
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_fan_reaches_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_white_two_higher_share_high
