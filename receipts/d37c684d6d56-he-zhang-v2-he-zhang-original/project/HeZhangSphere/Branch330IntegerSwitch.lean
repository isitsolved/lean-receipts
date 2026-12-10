import HeZhangSphere.Branch330IntegerGateway
import HeZhangSphere.Branch330IntegerLargeCap
import HeZhangSphere.Branch330MainPathRhombus

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private incident_to_other positive_layer_between from HeZhangSphere.Branch330MainPathRhombus
variable {n : ℕ} {G : Map n} (P Q : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem saddle_wedge_AB_port
    (part : (A ++ B ++ C).Perm G.faces) (bc : CoversOnce B)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {t : Face G} {v : Fin n} {h : ℕ} (tA : t.val ∈ A)
    (lev : height P r (corner t) = 6*(h+1)) (ear : LowWedge P r t v) :
    ∃ (q : Face G) (e : Edge G) (z : Fin n), q.val ∈ B ∧ v ∈ q.val ∧
      tail Q e = t ∧ head Q e = q ∧ atVertex v e ∧ atVertex z e ∧
      z ∈ t.val ∧ z ∈ q.val ∧ P.part z = false ∧ height P r (corner t) < height P r (center z) ∧
      level P r z = h+1 ∧ level P r v = h ∧
      0 < load P (layerPotential P r (h+1)) e := by
  obtain ⟨l,lB,vl⟩ := List.mem_flatten.mp (bc.mem_iff.mpr (List.mem_finRange v))
  let q : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lB]))⟩
  have vq : v ∈ q.val := vl
  have apart : t ≠ q := fun eq => main_A_not_B part tA (eq.symm ▸ lB)
  obtain ⟨e,ve,es⟩ := incident_dual_edge ear.1 vq apart
  obtain ⟨z,vz,ends⟩ := incident_to_other ve
  have zIn {f : Face G} (side : f ∈ sides e) : z ∈ f.val := by
    obtain ⟨src,dst⟩ := side_contains side
    exact ends.elim (fun e => e.2 ▸ dst) (fun e => e.1 ▸ src)
  have zt := zIn (show t ∈ sides e by rw [es]; simp)
  have zq := zIn (show q ∈ sides e by rw [es]; simp)
  have zHigh := ear.2.2.2 z (Disk.facial_induced vz ear.1 zt)
  have zB : P.part z = false := by simp [P.cross _ _ vz,ear.2.1]
  have zLev : level P r z = h+1 := by
    have height := height_of_radius P r zt
    simp [phase,zB,lev] at height
    unfold level
    omega
  have vLev : level P r v = h := by
    have height := height_of_radius P r ear.1
    have low := ear.2.2.1
    simp [phase,ear.2.1,lev] at height
    unfold level
    omega
  have pos := positive_layer_between (P := P) (r := r) ends (show level P r v < h+1 by omega)
    (show h+1 ≤ level P r z by omega)
  have tCol : classColor A B t = 0 := main_class_A_iff.mpr tA
  obtain ⟨et,eq⟩ := main_oriented_edge Q step es tCol (by simpa using main_class_B part lB)
  exact ⟨q,e,z,lB,vq,et,eq,ve,ends.elim (fun h => .inr h.2) (fun h => .inl h.1),
    zt,zq,zB,zHigh,zLev,vLev,pos⟩

/-- A specified first inward apex at the double saddle leaves an
actual AB gate on the B cap. This gate has an actual predecessor on
one of the two root rays and is preserved by the integer inward repair. -/
theorem integer_large_saddle_entry
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    {t d : Face G} {b w : Fin n} {h : ℕ} (lev : height P r (corner t) = 6*(h+1))
    (integer : 2 ≤ arity P r t) (mv : Inward P r t d b w)
    (peaks : IntegerPeakPair P r t A B)
    {f : Fin n → ℚ} (bands : InwardBands P r f)
    (fixed : ∀ x, level P r x < h+1 → f x = initial P r x)
    (values : ∀ x, level P r x = h+1 →
      f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)) :
    ∃ (a q : Face G) (u v z : Fin n) (e : Edge G),
      a.val ∈ A ∧ q.val ∈ B ∧ Fan P r a u ∧ Arrival P r a u t v ∧
      height P r (corner a) = 6*h ∧ MainArc Q a q ∧
      tail Q e = t ∧ head Q e = q ∧ load P f e = 1 ∧
      z ∈ q.val ∧ z ∈ t.val ∧ height P r (corner t) < height P r (center z) ∧
      Via (fun s => height P r (corner t) < height P r s) (center z) (corner peaks.bPeak) ∧
      height P r (corner q) = 6*(h+1) ∧
      0 < load P (indicator (fun x => decide ((h+1 : ℕ) ≤ f x))) e := by
  classical
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootCol : col r = 0 := main_class_A_iff.mpr ra
  have tA : t.val ∈ A := main_class_A_iff.mp
    ((saddle_root_color P r col proper integer).trans rootCol)
  obtain ⟨v₁,v₂,ne,l₁,l₂,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq
    none integer
  obtain ⟨q₁,e₁,z₁,q₁B,v₁q,t₁,q₁e,v₁e,z₁e,z₁t,z₁q,z₁b,z₁H,z₁Lev,v₁Lev,pos₁⟩ :=
    saddle_wedge_AB_port P Q r part bc step tA lev l₁
  obtain ⟨q₂,e₂,z₂,q₂B,v₂q,t₂,q₂e,v₂e,z₂e,z₂t,z₂q,z₂b,z₂H,z₂Lev,v₂Lev,pos₂⟩ :=
    saddle_wedge_AB_port P Q r part bc step tA lev l₂
  have different : q₁ ≠ q₂ := by
    intro eq
    have apart : t ≠ q₁ := fun h => main_A_not_B part tA (h.symm ▸ q₁B)
    have t₁ := (Disk.two_common_touch apart ne l₁.1 v₁q l₂.1 (eq.symm ▸ v₂q)).1
    have c := P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) t₁)
    simp [l₁.2.1,l₂.2.1] at c
  obtain ⟨q,e,z,v,qB,ear,vq,et,eq,vE,zE,zt,zq,zB,zH,zLev,vLev,zNe⟩ :
      ∃ (q : Face G) (e : Edge G) (z v : Fin n), q.val ∈ B ∧ LowWedge P r t v ∧ v ∈ q.val ∧
        tail Q e = t ∧ head Q e = q ∧ atVertex v e ∧ atVertex z e ∧
        z ∈ t.val ∧ z ∈ q.val ∧ P.part z = false ∧ height P r (corner t) < height P r (center z) ∧
        level P r z = h+1 ∧ level P r v = h ∧ z ≠ b := by
    by_cases first : z₁ = b
    · have second : z₂ ≠ b := by
        intro same
        exact different (Subtype.ext (common_vertex_unique (cover_separates bc)
          q₁B q₂B (first ▸ z₁q) (same ▸ z₂q)))
      exact ⟨q₂,e₂,z₂,v₂,q₂B,l₂,v₂q,t₂,q₂e,v₂e,z₂e,z₂t,z₂q,z₂b,z₂H,z₂Lev,v₂Lev,second⟩
    · exact ⟨q₁,e₁,z₁,v₁,q₁B,l₁,v₁q,t₁,q₁e,v₁e,z₁e,z₁t,z₁q,z₁b,z₁H,z₁Lev,v₁Lev,first⟩
  have bA : Via (fun s => height P r (corner t) < height P r s) (center b) (corner peaks.aPeak) := by
    obtain ⟨l,lt,lW,lH⟩ := pure_integer_saddle_high_white P r part ac bc cc qa qb qc ra sq integer none
    have lB := peaks.highWhiteToB l lt lW lH
    have bl : b ≠ l := fun e => by have c := mv.start.black; rw [e,lW] at c; contradiction
    have split := inward_wedge_separated_from_high_rim P r mv.start lt lH bl
    exact (peaks.cover _ mv.start.high).resolve_right (fun bB =>
      split ⟨bB.1,bB.2.trans (via_symm lB).2⟩)
  have zToB : Via (fun s => height P r (corner t) < height P r s) (center z) (corner peaks.bPeak) := by
    have split := inward_wedge_separated_from_high_rim P r mv.start zt zH zNe.symm
    exact (peaks.cover _ zH).resolve_left (fun zA =>
      split ⟨bA.1,bA.2.trans (via_symm zA).2⟩)
  obtain ⟨a,u,fan,arr⟩ := low_wedge_predecessor P r ear
  have aA : a.val ∈ A := main_class_A_iff.mp ((fan_root_color P r col proper fan).trans rootCol)
  have ah : height P r (corner a) = 6*h := by have := arr.unitRise; omega
  have tq : t ≠ q := fun eq => main_A_not_B part tA (eq.symm ▸ qB)
  have uq := other_corners_shared (G.symmetric _ _ arr.across) ear.1 arr.leftNew vq tq.symm
  have aq : a ≠ q := fun eq => main_A_not_B part aA (eq.symm ▸ qB)
  obtain ⟨pre,_,es⟩ := incident_dual_edge fan.2.1 uq aq
  obtain ⟨ap,qp⟩ := main_oriented_edge Q step es (main_class_A_iff.mpr aA)
    (by simpa using main_class_B part qB)
  have zW : z ≠ w := fun eq => by rw [eq,mv.white] at zB; contradiction
  have zF : f z = (h+1 : ℕ) := by simp [values z zLev,initial,zNe,zW,zLev]
  have vF : f v = h := by simp [fixed v (by omega),initial,vLev]
  have vz : v ≠ z := fun eq => by have c := ear.2.1; rw [eq,zB] at c; contradiction
  have loadF : load P f e = 1 := by
    rcases vE with vS|vT <;> rcases zE with zS|zT
    · exact (vz (vS.symm.trans zS)).elim
    · simp [load,vS,zT,ear.2.1,vF,zF]
    · simp [load,zS,vT,zB,vF,zF]
    · exact (vz (vT.symm.trans zT)).elim
  have qHeight : height P r (corner q) = 6*(h+1) := by
    have zv := height_mod P r (center z)
    have zqH := height_of_radius P r zq
    have vv := height_mod P r (center v)
    have vqH := height_of_radius P r vq
    simp [phase,zB] at zv zqH
    simp [phase,ear.2.1] at vv vqH
    unfold level at zLev vLev
    omega
  have fHit : 0 < load P (indicator (fun x => decide ((h+1 : ℕ) ≤ f x))) e := by
    have fvLt : ¬ (h : ℚ)+1 ≤ f v := by rw [vF]; linarith
    rcases vE with vS|vT <;> rcases zE with zS|zT
    · exact (vz (vS.symm.trans zS)).elim
    · simp [load,indicator,vS,zT,ear.2.1,fvLt,zF]
    · simp [load,indicator,zS,vT,zB,fvLt,zF]
    · exact (vz (vT.symm.trans zT)).elim
  exact ⟨a,q,u,v,z,e,aA,qB,fan,arr,ah,⟨pre,ap,qp⟩,et,eq,loadF,zq,zt,zH,zToB,qHeight,fHit⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_large_saddle_entry
