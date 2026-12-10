import HeZhangSphere.Branch330
import HeZhangSphere.Branch330MainPathRayPorts
import HeZhangSphere.ParallelLevelCountsSlope

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n}
variable (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
  (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
  (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
  (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
include part ac bc cc qa qb qc ra sq free

private theorem last_B_has_high_wedge {p g : Face G} {k : ℕ}
    (pB : p.val ∈ B) (gh : height P r (corner g) = 6*k)
    (ph : height P r (corner p) = 6*(k+1))
    (above : ∀ q : Face G, q ≠ p → height P r (corner q) < height P r (corner p))
    (gB : g.val ∈ B) (regular : arity P r g = 1) : ∃ x, HighWedge P r g x := by
  have gp : g ≠ p := by intro eq; rw [eq,ph] at gh; omega
  have noWhite {w : Fin n} (wg : w ∈ g.val) (ww : P.part w = true) :
      ¬height P r (corner g) < height P r (center w) := by
    intro high
    have hw : height P r (center w) = 6*k+4 := by
      have rad := height_of_radius P r wg
      simp [phase,ww,gh] at rad
      omega
    have noP : w ∉ p.val := fun wp => gp
      (Subtype.ext (common_vertex_unique (cover_separates bc) gB pB wg wp))
    have flat (q : Face G) (wq : w ∈ q.val) : height P r (corner q) = 6*k := by
      have rad := height_of_radius P r wq
      have lt := above q (fun eq => noP (eq ▸ wq))
      simp [phase,ww,hw] at rad
      omega
    apply saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free w
    refine ⟨fun q wq => by rw [flat q wq,hw]; omega,fun x adj => ?_⟩
    obtain ⟨q,_,_,wq,xq,_,_⟩ := edge_faces adj
    have rad := height_of_radius P r xq
    have xb : P.part x = false := by simp [P.cross _ _ adj,ww]
    simp [phase,xb,flat q wq] at rad
    omega
  have whiteNil : highs P r g true = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨wg,ww,hi⟩ := (high_mem P r).mp hw
    exact noWhite wg ww hi
  have balance := (caps P r g).1
  rw [whiteNil,List.length_nil,zero_add] at balance
  have pos : 0 < (highs P r g false).length := by unfold arity at regular; omega
  obtain ⟨x,xHigh⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨xg,xb,xh⟩ := (high_mem P r).mp xHigh
  refine ⟨x,xb,xg,xh,fun w touch => ?_⟩
  have wg := (touch_ends touch).2
  have ww : P.part w = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) touch),xb]
  exact lt_of_le_of_ne (le_of_not_gt (noWhite wg ww)) (radial_ne P r wg)

omit ac bc cc qa qb qc ra sq free part in
private theorem large_shore_of_face (R : Fin n → Bool) {q : Face G}
    (all : ∀ v ∈ q.val, R v = true) : largeShore R := by
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  obtain ⟨v,vq⟩ := List.exists_mem_of_length_pos (l := q.val) (by omega)
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) vq
  exact ⟨x,y,all x (touch_ends tx).2,all y (touch_ends ty).2,xy⟩

/-- At the unique possible narrow interior level the main path can
simultaneously leave the last A ear and enter the preceding B wedge. -/
theorem saddle_free_narrow_main_path {p : Face G} {k : ℕ}
    (pB : p.val ∈ B) (pNe : p ≠ r) (k2 : 2 ≤ k)
    (ph : height P r (corner p) = 6*(k+1))
    (above : ∀ g : Face G, g ≠ p → height P r (corner g) < height P r (corner p))
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1)
    (separate : ¬Disk.AdjacentSquares G)
    (one : originalLevelDifference P r k = 1) :
    ∃ (Q : Bipartition G) (d : LayerLinks P Q r p k)
      (path : EndPath Q (d.faces.length-1)),
      path.arcs.card = 2*A.length+B.length ∧
      (Q = P ∨ Q = reverseMainOrientation P) ∧
      (∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i) ∧
      (∀ j : Fin k, (tail Q (d.removed j)).val ∈ A ∧ (head Q (d.removed j)).val ∈ B ∧
        0 < load P (layerPotential P r (j.val+1)) (d.removed j)) ∧
      (∃ w, FullEar P r k w ∧ w ∈ (tail Q (d.removed ⟨k-1,by omega⟩)).val) ∧
      ∃ b, HighWedge P r (head Q (d.removed ⟨k-2,by omega⟩)) b := by
  classical
  obtain ⟨h,rfl⟩ : ∃ h, k = h+2 := ⟨k-2,by omega⟩
  let R := fun v => decide (h+2 ≤ level P r v)
  have inside : largeShore R := large_shore_of_face R (q := p) (by
    intro v vp
    have rad := height_of_radius P r vp
    apply decide_eq_true
    unfold level
    cases co : P.part v <;> simp [phase,co,ph] at rad <;> omega)
  have outside : largeShore (fun v => !R v) := large_shore_of_face _ (q := r) (by
    intro v vr
    have rad := incident_height (P := P) vr
    simp only [R,Bool.not_eq_true',decide_eq_false_iff_not,not_le]
    unfold level
    cases co : P.part v <;> simp [phase,co] at rad <;> omega)
  have none : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
        largeShore S ∧ largeShore (fun v => !S v) := by
    rintro ⟨S,cut,a,b⟩
    exact no_three_seam part ac bc cc qa qb qc S cut ⟨a,b⟩
  obtain ⟨w,wEars⟩ := full_level_ear_of_difference_one P r one inside outside none
  have ear := (mem_fullEars P r).mp wEars
  obtain ⟨l,lA,wl⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange w))
  let a : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lA]))⟩
  have aA : a.val ∈ A := lA
  have wa : w ∈ a.val := wl
  have ah := ear.2.2 a wa
  have wedge := full_ear_A_wedge part ac bc cc ra aA wa ear
  have peak0 : arity P r p = 0 := by simp [slots]
  have topOnly (q : Face G) (qH : 6*(h+2+1) ≤ height P r (corner q)) : q = p :=
    Classical.byContradiction (fun qp => Nat.not_lt_of_ge qH (ph ▸ above q qp))
  obtain ⟨_,_,_,_,count⟩ := saddle_free_original_narrow_terminal P r part ac bc cc
    qa qb qc ra sq free pNe peak0 ph topOnly separate k2 (by omega) one
  obtain ⟨Q,orient,step⟩ := increasing_main_orientation P (classColor A B)
    (classColor_proper part ac bc cc)
  have regular (q : Face G) (i : ℕ) (i0 : 0 < i) (ik : i ≤ h+2)
      (qh : height P r (corner q) = 6*i) : arity P r q = 1 := by
    have qr : q ≠ r := by intro eq; rw [eq,root_height] at qh; omega
    have qp : q ≠ p := by intro eq; rw [eq,ph] at qh; omega
    simp [slots,qr,qp]
  have noCenter := saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free
  have Btop (g : Face G) (gB : g.val ∈ B) (gH : height P r (corner g) = 6*(h+2)) :
      ∃ b, HighWedge P r g b :=
    last_B_has_high_wedge P r part ac bc cc qa qb qc ra sq free pB gH ph above gB
      (regular g (h+2) (by omega) le_rfl gH)
  have wedgeCount : (levelHighWedges P r (h+1)).card = (levelHighWedges P r (h+2)).card := by
    rw [show h+1 = (h+2+1)-2 by omega]
    exact count
  obtain ⟨port,b,bHigh⟩ := ray_ports_last_two part ac bc cc ra orient step
    regular noCenter wedgeCount Btop aA ah wedge
  obtain ⟨t,e,tB,es,th⟩ := saddle_free_AB_rise P r part ac bc cc qa qb qc ra sq free aA
  have tp : t = p := topOnly t (by omega)
  subst t
  obtain ⟨ta,hp⟩ := main_oriented_edge Q step es (main_class_A_iff.mpr aA)
    (by simpa using main_class_B part pB)
  have leave : MainArc Q (tail Q (port.removed ⟨h+2-1,by omega⟩)) p := by
    have idx : (⟨h+2-1,by omega⟩ : Fin (h+2)) = Fin.last (h+1) := Fin.ext (by simp)
    rw [idx,port.arrive]
    exact ⟨e,ta,hp⟩
  let d := saddle_free_link_layers_of_ports P r part ac bc cc qa qb qc ra sq free orient
    (show 0 < h+2 by omega) ph above slots port.removed port.port port.enter leave port.link
  obtain ⟨path,card,rank⟩ := saddle_free_augmented_main_path_of_links P Q r part ac bc cc
    qa qb qc ra sq free orient step d pB above slots port.port
  refine ⟨Q,d,path,card,orient,rank,port.port,⟨w,ear,?_⟩,b,?_⟩
  · change w ∈ (tail Q (port.removed ⟨h+2-1,by omega⟩)).val
    have eq : (⟨h+2-1,by omega⟩ : Fin (h+2)) = Fin.last (h+1) := Fin.ext (by simp)
    rw [eq,port.arrive]
    exact wa
  · change HighWedge P r (head Q (port.removed ⟨h+2-2,by omega⟩)) b
    have eq : (⟨h+2-2,by omega⟩ : Fin (h+2)) = (Fin.last h).castSucc := Fin.ext (by simp)
    simpa only [eq] using bHigh

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_narrow_main_path
