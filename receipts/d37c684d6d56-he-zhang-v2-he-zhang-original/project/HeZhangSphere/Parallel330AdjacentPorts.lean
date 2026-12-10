import HeZhangSphere.Branch411TriangleSplit
import HeZhangSphere.Branch330Adjacent

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj

/-- At deficit two the unique possible index defect is necessary and
there is no room for a second strict centroid peak. -/
theorem adjacent_deficit_two_centroid_index
    (size : (TriangleRoot.support P o).card + 2 = G.faces.length) :
    (∃ v ∈ faceDefects P o, BlackFaceStop P o v ∨ WhiteFaceStop P o v) ∧
    (∀ v, FaceCenterPeak P o v → v = o) := by
  classical
  have cap := one_face_defect P o white oi oj ij si sj
  have lower := face_root_support_lower P o white oi oj ij si sj
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (faceDefects P o).card by omega)
  have defect {v} (hv : v ∈ faceDefects P o) :
      BlackFaceStop P o v ∨ WhiteFaceStop P o v := by
    have h := (Finset.mem_filter.mp hv).2
    cases co : P.part v
    · exact Or.inl ((face_black_index P o white oi oj ij si sj co).resolve_left (by omega)).2
    · exact Or.inr ((face_white_index P o white oi oj ij si sj co).resolve_left (by omega)).2
  refine ⟨⟨d,hd,defect hd⟩,?_⟩
  intro v vp
  by_contra vo
  have extra := triangle_peak_index P o white vo vp.1 vp.2
  have point (w : Fin n) : faceMarkCount P o w + (if w = o then 1 else 0) +
      (if w = v then 1 else 0) ≤
        faceSelectedDegree P o w + 1 + (if w ∈ faceDefects P o then 1 else 0) := by
    by_cases wo : w = o
    · subst w
      have root := root_mark_le_degree P o white
      simp only [if_true,if_neg (Ne.symm vo),add_zero]
      omega
    by_cases wv : w = v
    · subst w
      simp only [if_neg vo,if_true,add_zero]
      omega
    simp only [if_neg wo,if_neg wv,add_zero]
    by_cases bad : w ∈ faceDefects P o
    · rw [if_pos bad]
      cases co : P.part w
      · rcases face_black_index P o white oi oj ij si sj co with h|h <;> omega
      · rcases face_white_index P o white oi oj ij si sj co with h|h <;> omega
    · rw [if_neg bad]
      have h : ¬(faceSelectedDegree P o w + 1 < faceMarkCount P o w) := by
        simpa [faceDefects] using bad
      omega
  have all := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter,sum_root_selected_degree P o white] at all
  change (∑ w : Fin n, faceMarkCount P o w) + 1 + 1 ≤
    2*(TriangleRoot.support P o).card + n + (faceDefects P o).card at all
  have e := triangular_marked_euler P o white
  have sphere := G.sphere
  rw [dart_count G] at sphere
  omega

omit white oi oj ij si sj in
theorem face_route_of_two_low_blacks (onlyRoot : ∀ v, FaceCenterPeak P o v → v = o)
    {g : Face G} (pos : 0 < dist P o (corner g)) {b d : Fin n} (bd : b ≠ d)
    (bm : b ∈ faceLows P o g false) (dm : d ∈ faceLows P o g false)
    (white : P.part o = true) :
    ∃ p, FaceStrand P o g p := by
  classical
  by_cases flat : flatFace P o g
  · exact ⟨g,.peak flat⟩
  have d0 : faceDegree P o g ≠ 0 := fun eq => flat ((degree_zero_iff P o white g).mp eq)
  have no : o ∉ g.val := fun h => (Nat.ne_of_gt pos) (at_corner P o h)
  have diff := face_degree_low_difference P o white g
  simp only [if_neg no,add_zero] at diff
  have cap := face_low_cap P o g true
  have two : 2 ≤ (faceLows P o g false).card := Finset.one_lt_card.mpr ⟨b,bm,d,dm,bd⟩
  have whites := Fold.face_whites P g
  have tot := (List.filter_append_perm P.part g.val).length_eq
  simp only [List.length_append] at tot
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  have lowWhites : (faceLows P o g true).card = (g.val.filter P.part).length := by omega
  let L := g.val.toFinset.filter (fun v => P.part v = true)
  have equals : faceLows P o g true = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro x xl
      obtain ⟨xg,xw,_⟩ := (face_low_mem P o).mp xl
      simp [L,xg,xw]
    · have eq : L = (g.val.filter P.part).toFinset := by ext x; simp [L]
      rw [eq,List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp g.property)).1.filter _)]
      omega
  have existsHigh : ∃ x ∈ g.val, P.part x = false ∧ dist P o (corner g) < dist P o (center x) := by
    by_contra! noHigh
    let K := (g.val.filter (fun v => !P.part v)).toFinset
    have sub : K ⊆ faceLows P o g false := by
      intro x xK
      obtain ⟨xg,xb⟩ : x ∈ g.val ∧ P.part x = false := by simpa [K] using xK
      have r := triangle_radius P o xg
      simp [phase,xb] at r
      exact (face_low_mem P o).mpr ⟨xg,xb,by have := noHigh x xg xb; omega⟩
    have bound := Finset.card_le_card sub
    unfold K at bound
    rw [List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp g.property)).1.filter _)] at bound
    omega
  obtain ⟨x,xg,xb,xh⟩ := existsHigh
  have wedge : FaceHighWedge P o g x := ⟨xb,xg,xh,fun w hit => by
    have wg := (Fold.touch_ends hit).2
    have ww : P.part w = true :=
      by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) hit),xb]
    have mem : w ∈ L := by simp [L,wg,ww]
    exact ((face_low_mem P o).mp (equals.symm ▸ mem)).2.2⟩
  obtain ⟨p,strand,_⟩ := face_wedge_strand P o wedge white pos onlyRoot
  exact ⟨p,strand⟩

omit oi oj ij si sj in
/-- The two high corners adjacent to the incoming edge of a residue-two
stop each have an actual inward strand. Their first levels are measured
from the final original fan. -/
theorem adjacent_two_thirds_ports (onlyRoot : ∀ v, FaceCenterPeak P o v → v = o)
    {w : Fin n} (stop : WhiteFaceStop P o w) :
    ∃ (p t u v : Face G) (b : Fin n), LastFaceBand P o p t b w ∧
      dist P o (corner t) = dist P o (corner p) ∧ u ≠ v ∧
      b ∈ u.val ∧ w ∈ u.val ∧ b ∈ v.val ∧ w ∈ v.val ∧
      dist P o (corner u) = dist P o (corner p) + 6 ∧
      dist P o (corner v) = dist P o (corner p) + 6 ∧
      (∃ a, FaceStrand P o u a) ∧ (∃ a, FaceStrand P o v a) := by
  obtain ⟨p,t,b,band,low⟩ := stop.terminal
  obtain ⟨u,v,uv,bu,wu,bv,wv⟩ := Fold.edge_faces band.across
  have rise {g : Face G} (bg : b ∈ g.val) (wg : w ∈ g.val) :
      dist P o (corner g) = dist P o (corner p) + 6 :=
    band.fan.2.2 g bg (fun e => band.leftOld (e ▸ wg))
  have go {g : Face G} (bg : b ∈ g.val) (wg : w ∈ g.val) : ∃ a, FaceStrand P o g a := by
    have gh := rise bg wg
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
    have lowNbr {z} (tz : Touch g.val w z) : z ∈ faceLows P o g false := by
      have adj := touch_adj (List.mem_toFinset.mp g.property) tz
      have bz : P.part z = false := by simp [P.cross _ _ adj,stop.white]
      refine (face_low_mem P o).mpr ⟨(Fold.touch_ends tz).2,bz,?_⟩
      by_cases e : z = b
      · subst z
        have rad := triangle_radius P o band.fan.2.1
        simp [phase,band.fan.1] at rad
        omega
      · have zt : z ∈ t.val := by
          by_contra nt
          exact e (Fold.next_white_unique band.zq adj (G.symmetric _ _ band.across) nt band.leftNew)
        have rad := triangle_radius P o zt
        simp [phase,bz] at rad
        omega
    exact face_route_of_two_low_blacks P o onlyRoot (by omega) xy (lowNbr tx) (lowNbr ty) white
  exact ⟨p,t,u,v,b,band,low,uv,bu,wu,bv,wv,rise bu wu,rise bv wv,go bu wu,go bv wv⟩

#print axioms adjacent_deficit_two_centroid_index
#print axioms adjacent_two_thirds_ports
end HeZhang.FacialMap.Sphere.Branch330
