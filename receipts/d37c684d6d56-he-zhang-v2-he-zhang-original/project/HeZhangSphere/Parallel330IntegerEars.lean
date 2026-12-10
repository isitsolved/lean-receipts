import HeZhangSphere.FourSimple
import HeZhangSphere.Branch600Pairing
import HeZhangSphere.Branch600Bands
import HeZhangSphere.Branch330InwardCut
import HeZhangSphere.Branch600SquareCircuit
import HeZhangSphere.Branch600ShortCut
import HeZhangSphere.SeparatingTriangle

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Once the two root rays end at distinct wedges of one integer saddle,
there is no fan at or above its corner height. -/
theorem double_integer_no_fan (sq : r.val.length = 4) {t : Face G}
    (saddle : 2 ≤ arity P r t) {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r t x) (wy : LowWedge P r t y)
    {q : Face G} {v : Fin n} (above : height P r (corner t) ≤ height P r (corner q))
    (fan : Fan P r q v) : False := by
  obtain ⟨a,ar,ab,ea⟩ := saddle_wedge_on_terminal_arm P r saddle wx
  obtain ⟨b,br,bb,eb⟩ := saddle_wedge_on_terminal_arm P r saddle wy
  have ne : a ≠ b := fun eq => xy (terminal_unique P r ea (eq.symm ▸ eb)).2
  obtain ⟨c,k,arm,level⟩ := every_fan_on_arm P r fan
  have root := arm.base_fan P r
  let roots := r.val.filter (fun v => !P.part v)
  have mem {v : Fin n} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ roots := by
    simp [roots,vr,vb]
  have len : roots.length = 2 := by
    have tot := (List.filter_append_perm P.part r.val).length_eq
    have wh := face_whites P r
    simp only [List.length_append] at tot
    unfold roots
    omega
  have origin : c = a ∨ c = b := by
    by_contra! no
    have nd : [a,b,c].Nodup := by simp [ne,no.1.symm,no.2.symm]
    have bound := packing_length _ roots nd (by simp [mem ar ab,mem br bb,mem root.2.1 root.1])
    simp [len] at bound
  have impossible {d : Fin n} {z : Fin n} (ended : ArmEnds P r d t z)
      (same : Arm P r d k q v) : False := by
    obtain ⟨j,p,u,prev,arrival,_⟩ := ended
    have stopped : Stop P r p u (corner t) := .integer arrival saddle
    have le := stopped_arm_max_index P r prev stopped same
    have past := arm_height P r prev
    have rise := arrival.unitRise
    omega
  rcases origin with rfl | rfl
  · exact impossible ea arm
  · exact impossible eb arm

/-- At the double-wedge level and above, every ordinary low ear would
require a fan after its root ray has ended. -/
theorem double_integer_ordinary_ears_empty (sq : r.val.length = 4) {t : Face G}
    (saddle : 2 ≤ arity P r t) {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r t x) (wy : LowWedge P r t y)
    (s : Face G → Bool) {k : ℕ} (above : height P r (corner t) ≤ 6*k) :
    Branch411.ordinaryEars P r s k = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨q,v,fan,h,_,_⟩ := Branch411.ordinary_ear_fan P r hw
  exact double_integer_no_fan P r sq saddle xy wx wy (h.symm ▸ above) fan

/-- A constant-level cut at or above the integer double saddle has at most
three high-side boundary edges after a one-strand inward repair. -/
theorem double_integer_inward_width (sq : r.val.length = 4) {t : Face G}
    (saddle : 2 ≤ arity P r t) {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r t x) (wy : LowWedge P r t y)
    {f : Fin n → ℚ} (bands : InwardBands P r f)
    (bin : Binary P f) (fixedZero : ∀ x, level P r x = 0 → f x = 0)
    {s : Face G → Bool} {k : ℕ} (above : height P r (corner t) ≤ 6*k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) :
    ∃ p : Fin n → ℕ, (∀ x, (p x : ℚ) = f x) ∧
      3 ∣ boundaryLength (G := G) (highPart p s (!s r) k) ∧
      boundaryLength (G := G) (highPart p s (!s r) k) ≤ 3 := by
  obtain ⟨p,hp,div,width,_⟩ := bands.width P r bin fixedZero cut zero
  refine ⟨p,hp,div,?_⟩
  simpa [double_integer_ordinary_ears_empty P r sq saddle xy wx wy s above] using width


private theorem exterior_corner_at_root_edge {a o x : Fin n}
    (oa : a ∈ G.neighbors o) (ax : x ∈ G.neighbors a)
    (ar : a ∈ r.val) (orr : o ∈ r.val) (xr : x ∉ r.val) :
    ∃ g : Face G, g ≠ r ∧ o ∈ g.val ∧ a ∈ g.val ∧ x ∈ g.val := by
  obtain ⟨g,h,gh,og,ag,oh,ah⟩ := edge_faces oa
  have side : ∃ g : Face G, g ≠ r ∧ o ∈ g.val ∧ a ∈ g.val := by
    by_cases gr : g = r
    · exact ⟨h,fun hr => gh (gr.trans hr.symm),oh,ah⟩
    · exact ⟨g,gr,og,ag⟩
  obtain ⟨g,gr,og,ag⟩ := side
  obtain ⟨i,j,ij,ai,xi,aj,xj⟩ := edge_faces ax
  have ir : i ≠ r := fun e => xr (e ▸ xi)
  have jr : j ≠ r := fun e => xr (e ▸ xj)
  rcases triangle_faces ar ai aj ir.symm jr.symm ij ag with rfl|rfl|rfl
  · exact False.elim (gr rfl)
  · exact ⟨g,ir,og,ag,xi⟩
  · exact ⟨g,jr,og,ag,xj⟩

/-- Two root rays meeting at the first integer band force an actual
square adjacent to the square source if every dual triangle is facial. -/
theorem double_integer_first_adjacent (sq : r.val.length = 4)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v))
    {t : Face G} (saddle : 2 ≤ arity P r t) (first : height P r (corner t) = 6)
    {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r t x) (wy : LowWedge P r t y) : Disk.AdjacentSquares G := by
  classical
  obtain ⟨u,ur,ub,eu⟩ := saddle_wedge_on_terminal_arm P r saddle wx
  obtain ⟨w,wr,wb,ew⟩ := saddle_wedge_on_terminal_arm P r saddle wy
  have uw : u ≠ w := fun eq => xy (terminal_unique P r eu (eq.symm ▸ ew)).2
  have arrival {d z : Fin n} (end' : ArmEnds P r d t z) : Arrival P r r d t z := by
    obtain ⟨j,q,v,arm,arr,_⟩ := end'
    have h := arm_height P r arm
    have rise := arr.unitRise
    have j0 : j = 0 := by omega
    subst j
    cases arm
    exact arr
  have ax := arrival eu
  have ay := arrival ew
  have whites := face_whites P r
  obtain ⟨o,om⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
  obtain ⟨orr,ow⟩ := List.mem_filter.mp om
  obtain ⟨a,b,ab,oa,ob⟩ := two_neighbors (List.mem_toFinset.mp r.property) orr
  have oa' := touch_adj (List.mem_toFinset.mp r.property) oa
  have ob' := touch_adj (List.mem_toFinset.mp r.property) ob
  have ar := (touch_ends oa).2
  have br := (touch_ends ob).2
  have aBlack : P.part a = false := by simpa [ow] using P.cross _ _ oa'
  have bBlack : P.part b = false := by simpa [ow] using P.cross _ _ ob'
  let roots := r.val.filter (fun v => !P.part v)
  have mem {v : Fin n} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ roots := by
    simp [roots,vr,vb]
  have len : roots.length = 2 := by
    have tot := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at tot
    unfold roots
    omega
  have exhaustive {v : Fin n} (vr : v ∈ r.val) (vb : P.part v = false) : v = a ∨ v = b := by
    by_contra! ne
    have nd : [a,b,v].Nodup := by simp [ab,ne.1.symm,ne.2.symm]
    have pack := packing_length _ roots nd (by simp [mem ar aBlack,mem br bBlack,mem vr vb])
    simp [len] at pack
  have build {a b x y : Fin n} (ab : a ≠ b) (oa : a ∈ G.neighbors o) (ob : b ∈ G.neighbors o)
      (ar : a ∈ r.val) (br : b ∈ r.val) (aBlack : P.part a = false)
      (ax : Arrival P r r a t x) (ay : Arrival P r r b t y) : Disk.AdjacentSquares G := by
    obtain ⟨g,gr,og,ag,xg⟩ := exterior_corner_at_root_edge r oa ax.across ar orr ax.leftOld
    obtain ⟨h,hr,oh,bh,yh⟩ := exterior_corner_at_root_edge r ob ay.across br orr ay.leftOld
    have gh : g ≠ h := by
      intro e
      have touch := (Disk.two_common_touch gr.symm ab ar ag br (e ▸ bh)).1
      have adj := touch_adj (List.mem_toFinset.mp r.property) touch
      have bBlack : P.part b = false := by simpa [ow] using P.cross _ _ ob
      simpa [aBlack,bBlack] using P.cross _ _ adj
    have tg : t ≠ g := fun e => ax.leftNew (e.symm ▸ ag)
    have th : t ≠ h := fun e => ay.leftNew (e.symm ▸ bh)
    have common : ∃ v, v ∈ g.val ∧ v ∈ h.val ∧ v ∈ t.val := by
      by_contra empty
      exact noThree (three_cut_of_nonfacial_triangle
        (Disk.adjacent_of_incident_faces og oh gh)
        (Disk.adjacent_of_incident_faces yh ay.wedge.1 th.symm)
        (Disk.adjacent_of_incident_faces ax.wedge.1 xg tg)
        gh th.symm tg empty)
    obtain ⟨v,vg,vh,vt⟩ := common
    have tr : t ≠ r := fun e => ax.leftNew (e.symm ▸ ar)
    have ov : o ≠ v := by
      intro e
      rcases triangle_faces orr og oh gr.symm hr.symm gh (e.symm ▸ vt) with p|p|p
      · exact tr p
      · exact tg p
      · exact th p
    have ovAdj := touch_adj (List.mem_toFinset.mp g.property)
      (Disk.two_common_touch gh ov og oh vg vh).1
    have vb : P.part v = false := by simpa [ow] using P.cross _ _ ovAdj
    have vx : v ≠ x := by
      intro eq
      rw [eq,ax.wedge.2.1] at vb
      contradiction
    have vxAdj := touch_adj (List.mem_toFinset.mp g.property)
      (Disk.two_common_touch tg.symm vx vg vt xg ax.wedge.1).1
    have ox : o ≠ x := fun e => ax.leftOld (e ▸ orr)
    have av : a ≠ v := by
      intro eq
      exact ax.leftNew (eq.symm ▸ vt)
    obtain ⟨f,fs,of',xf,af,vf⟩ := Disk.square_of_common_neighbors ox av oa ovAdj
      (G.symmetric _ _ ax.across) (G.symmetric _ _ vxAdj)
    exact ⟨r,f,o,fun e => ax.leftOld (e.symm ▸ xf),sq,fs,orr,of'⟩
  rcases exhaustive ur ub with ua|ub'
  · rcases exhaustive wr wb with wa|wb'
    · exact False.elim (uw (ua.trans wa.symm))
    · exact build ab oa' ob' ar br aBlack (ua ▸ ax) (wb' ▸ ay)
  · rcases exhaustive wr wb with wa|wb'
    · exact build ab oa' ob' ar br aBlack (wa ▸ ay) (ub' ▸ ax)
    · exact False.elim (uw (ub'.trans wb'.symm))

/-- With isolated squares and no nontrivial three-seam, the two root
rays can meet only strictly above the first band. -/
theorem double_integer_after_first (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v))
    {t : Face G} (saddle : 2 ≤ arity P r t)
    {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r t x) (wy : LowWedge P r t y) :
    6 < height P r (corner t) := by
  have divisible := height_mod P r (corner t)
  simp [phase] at divisible
  have positive : 0 < height P r (corner t) := by have := wx.2.2.1; omega
  by_contra! small
  have first : height P r (corner t) = 6 := by omega
  exact separate (double_integer_first_adjacent P r sq noThree saddle first xy wx wy)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_no_fan
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_ordinary_ears_empty
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_inward_width

#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_first_adjacent
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_after_first
