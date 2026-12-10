import HeZhangSphere.BondCycle
import HeZhangSphere.Branch600SquareCircuit
import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
open private first_black from HeZhangSphere.RootAnchor
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- For isolated squares an old level-zero crossing uses a root edge.
A white vertex outside the root cannot have two black root neighbours:
with either root white vertex they would form an adjacent square. -/
theorem integer_zero_crossing_root (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {s : Face G → Bool} (old : BoundaryAt s (level P r) 0)
    {e : Edge G} (cross : BondEdge s e) : r ∈ sides e := by
  classical
  have rootBlack {v} (black : P.part v = false) (lev : level P r v = 0) : v ∈ r.val := by
    have mod := height_mod P r (center v)
    simp [phase,black] at mod
    unfold level at lev
    exact first_black black (by omega)
  have whiteRoot : ∃ o ∈ r.val, P.part o = true := by
    have len := face_whites P r
    obtain ⟨o,ho⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
    exact ⟨o,(List.mem_filter.mp ho).1,(List.mem_filter.mp ho).2⟩
  have uniqueBlack {x y u v : Fin n} (xr : x ∈ r.val) (yr : y ∈ r.val) (ur : u ∈ r.val) (vr : v ∈ r.val)
      (xb : P.part x = false) (yb : P.part y = false) (ub : P.part u = false) (vb : P.part v = false)
      (xy : x ≠ y) (uv : u ≠ v) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    let B := r.val.filter (fun u => !P.part u)
    have eq := (List.filter_append_perm P.part r.val).length_eq
    have count := face_whites P r
    simp only [List.length_append] at eq
    have length : B.length = 2 := by unfold B; omega
    have base {z} (zr : z ∈ r.val) (zb : P.part z = false) : z ∈ B := by simp [B,zr,zb]
    have which {z} (zr : z ∈ r.val) (zb : P.part z = false) : z = u ∨ z = v := by
      by_contra! bad
      have le := packing_length [z,u,v] B (by simp [bad.1,bad.2,uv])
        (by simp [base zr zb,base ur ub,base vr vb])
      simp [length] at le
    rcases which xr xb with xU|xV <;> rcases which yr yb with yU|yV
    · exact False.elim (xy (xU.trans yU.symm))
    · exact Or.inl ⟨xU,yV⟩
    · exact Or.inr ⟨xV,yU⟩
    · exact False.elim (xy (xV.trans yV.symm))
  have vertex {z} (hit : ∃ e : Edge G, BondEdge s e ∧ atVertex z e) : z ∈ r.val := by
    obtain ⟨d,dc,dz⟩ := hit
    have dz' : d ∈ incidentBondEdges s z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dc,dz⟩
    have card : (incidentBondEdges s z).card = 2 := by
      have pos := Finset.card_pos.mpr ⟨d,dz'⟩
      rcases even_boundary_degree s z with h|h <;> omega
    obtain ⟨a,az,c,cz,ac⟩ := Finset.one_lt_card.mp (show 1 < (incidentBondEdges s z).card by omega)
    have neigh {j} (hj : j ∈ incidentBondEdges s z) :
        ∃ x, x ∈ G.neighbors z ∧ level P r x = 0 ∧ level P r z = 0 ∧ atVertex x j := by
      obtain ⟨_,jc,jz⟩ := Finset.mem_filter.mp hj
      obtain ⟨left,right⟩ := old j jc
      have adj : dst G j ∈ G.neighbors (src G j) := adjacent G j.val
      rcases jz with eq|eq
      · exact ⟨dst G j,eq ▸ adj,right,eq ▸ left,Or.inr rfl⟩
      · exact ⟨src G j,eq ▸ G.symmetric _ _ adj,left,eq ▸ right,Or.inl rfl⟩
    obtain ⟨x,zx,x0,z0,xa⟩ := neigh az
    obtain ⟨y,zy,y0,_,yc⟩ := neigh cz
    cases color : P.part z with
    | false => exact rootBlack color z0
    | true =>
      by_contra zr
      have xz : z ≠ x := unequal G (dartOf G zx)
      have xy : x ≠ y := by
        rintro rfl
        exact ac (primal_pair_unique xz (Finset.mem_filter.mp az).2.2 xa (Finset.mem_filter.mp cz).2.2 yc)
      have xb : P.part x = false := by simpa [color] using P.cross _ _ zx
      have yb : P.part y = false := by simpa [color] using P.cross _ _ zy
      have xr := rootBlack xb x0
      have yr := rootBlack yb y0
      obtain ⟨o,orr,ow⟩ := whiteRoot
      obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors (List.mem_toFinset.mp r.property) orr
      have ou := touch_adj (List.mem_toFinset.mp r.property) tu
      have ov := touch_adj (List.mem_toFinset.mp r.property) tv
      have ub : P.part u = false := by simpa [ow] using P.cross _ _ ou
      have vb : P.part v = false := by simpa [ow] using P.cross _ _ ov
      have zoo : z ≠ o := fun eq => zr (eq.symm ▸ orr)
      have both := uniqueBlack xr yr (touch_ends tu).2 (touch_ends tv).2 xb yb ub vb xy uv
      have ox : x ∈ G.neighbors o := both.elim (fun h => h.1.symm ▸ ou) (fun h => h.1.symm ▸ ov)
      have oy : y ∈ G.neighbors o := both.elim (fun h => h.2.symm ▸ ov) (fun h => h.2.symm ▸ ou)
      obtain ⟨f,len,zf,of',_,_⟩ := Disk.square_of_common_neighbors zoo xy zx zy ox oy
      exact sep ⟨r,f,o,fun eq => zr (eq.symm ▸ zf),sq,len,orr,of'⟩
  have l := vertex ⟨e,cross,Or.inl rfl⟩
  have rr := vertex ⟨e,cross,Or.inr rfl⟩
  rcases Disk.facial_induced (adjacent G e.val) l rr with h|h
  · have side : left G e = r := (faceOf_eq G (d := e.val)).mpr h
    simp [sides,side]
  · have side : right G e = r := (faceOf_eq G (d := reverseDart G e.val)).mpr h
    simp [sides,side]

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_zero_crossing_root
