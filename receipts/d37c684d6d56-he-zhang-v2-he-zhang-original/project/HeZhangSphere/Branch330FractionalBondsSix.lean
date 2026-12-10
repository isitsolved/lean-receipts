import HeZhangSphere.Branch330FractionalBondsRollback
import HeZhangSphere.Branch222IntegerTerminalCap
import HeZhangSphere.Branch330Split

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem original_dot_above {s : Face G → Bool} {h : ℕ}
    {w : Fin n} (wh : level P r w = h) {x : Fin n}
    (rx : highShore P r s h x = true) :
    height P r (center w) < height P r (center x) := by
  classical
  have gt := (of_decide_eq_true rx).1
  unfold level at wh gt
  omega

/-- A six-edge old high shore containing an entire integer peak is
connected once there are no nontrivial three-edge cuts. -/
private theorem six_shore_connected {s : Face G → Bool} {h : ℕ}
    (six : boundaryLength (G := G) (highShore P r s h) = 6)
    (outside : ∃ v, highShore P r s h v = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {p : Face G} (inside : ∀ x ∈ p.val, highShore P r s h x = true) :
    (Disk.shoreGraph G (highShore P r s h)).Preconnected := by
  classical
  by_contra dis
  rcases Disk.six_components _ (by omega) outside dis with two |three
  · have sub : p.val.toFinset ⊆ vertices (highShore P r s h) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside x (List.mem_toFinset.mp hx)⟩
    have count := Finset.card_le_card sub
    rw [two,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp p.property)).1] at count
    have size := (G.facial _ (List.mem_toFinset.mp p.property)).2
    omega
  · exact noThree three

/-- Both upper corners of a two-thirds saddle cannot hit one connected
old high shore at its lower integer band. -/
private theorem no_fractional_inside_connected_six {s : Face G → Bool} {h : ℕ}
    (conn : (Disk.shoreGraph G (highShore P r s h)).Preconnected)
    (faceHits : ∀ g : Face G, s g = !s r → ∃ v ∈ g.val, highShore P r s h v = true)
    {a q : Face G} {b w : Fin n} (fr : TwoThirds P r a b w q) (wh : level P r w = h)
    (on : ∀ g : Face G, b ∈ g.val → w ∈ g.val → s g = !s r) : False := by
  classical
  let R := highShore P r s h
  let D (z : Site G) := height P r (center w) < height P r z
  have above {x} (rx : R x = true) : D (center x) := original_dot_above P r wh rx
  have connect {x y : Fin n} (xr : R x = true) (yr : R y = true) :
      Via D (center x) (center y) := by
    obtain ⟨walk⟩ := conn ⟨x,xr⟩ ⟨y,yr⟩
    have traverse {a b : {v : Fin n // R v = true}} (walk : (Disk.shoreGraph G R).Walk a b) :
        Via D (center a.val) (center b.val) := by
      induction walk with
      | @nil a => exact ⟨above a.property,.refl⟩
      | @cons a b _ adj _ ih =>
        exact ⟨above a.property,(Relation.ReflTransGen.single
          ⟨Spoke.across adj,above a.property,above b.property⟩).trans ih.2⟩
    exact traverse walk
  obtain ⟨i,j,ne,bi,wi,bj,wj⟩ := edge_faces fr.across
  have hi {g : Face G} (bg : b ∈ g.val) (wg : w ∈ g.val) : D (corner g) := by
    have rise := fr.fan.2.2 g bg (fun eq => fr.outside (eq ▸ wg))
    obtain ⟨_,_,_,hk,ww⟩ := two_thirds_trace P r fr
    dsimp only [D]
    omega
  obtain ⟨x,xi,xr⟩ := faceHits i (on i bi wi)
  obtain ⟨y,yj,yr⟩ := faceHits j (on j bj wj)
  have path : Via D (corner i) (corner j) :=
    ⟨hi bi wi,((Relation.ReflTransGen.single ⟨.out xi,hi bi wi,above xr⟩).trans
      (connect xr yr).2).tail ⟨.back yj,above yr,hi bj wj⟩⟩
  have apart := two_thirds_split P r fr
  rcases two_thirds_sides P r fr ne bi wi bj wj with ⟨l,d⟩|⟨l,d⟩
  · exact apart (l.symm ▸ d.symm ▸ path)
  · exact apart (l.symm ▸ d.symm ▸ via_symm path)

/-- The repaired high witness in an exceptional low face is exactly the
black endpoint of the outgoing move at this band. -/
theorem exceptional_high_is_outgoing_fan {m u f} (rep : Repaired P r m u f) {s : Face G → Bool} {h : ℕ}
    {q : Face G} (qh : height P r (corner q) = 6*h)
    {v : Fin n} (vq : v ∈ q.val) (vr : repairedHigh r f s h v = true) : Fan P r q v := by
  classical
  have vf := (of_decide_eq_true vr).1
  have old_le : level P r v ≤ h := by
    have rad := height_of_radius P r vq
    cases c : P.part v <;> simp [phase,c] at rad <;> unfold level <;> omega
  have old_eq : level P r v = h := by
    by_contra no
    have ub : (level P r v : ℚ)+1 ≤ h := by exact_mod_cast (show level P r v+1 ≤ h by omega)
    rcases rep.range P r v with z|z <;> unfold Branch411.initial at z <;> linarith
  have move : f v ≠ Branch411.initial P r v := by simpa [Branch411.initial,old_eq] using vf.ne'
  rcases rep.band P r h with fixed|⟨a,d,b,w,fan,arr,lb,lw,values⟩
  · exact False.elim (move (fixed v old_eq))
  have lev := (arrival_levels P r fan arr).1
  have mod := height_mod P r (corner a)
  simp [phase,lb] at lev mod
  have ha : height P r (corner a) = 6*h := by omega
  have qn : w ∉ q.val := by
    intro wq
    have aq : q ≠ a := fun e => arr.leftOld (e ▸ wq)
    by_cases dq : q = d
    · have rise := arr.unitRise
      rw [dq] at qh
      omega
    · have bq := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew wq dq
      have rise := fan.2.2 q bq aq
      omega
  have vb : v = b := by
    apply Classical.byContradiction
    intro hNo
    have vw : v ≠ w := fun e => qn (e ▸ vq)
    exact move (by simpa [hNo,vw] using values v old_eq)
  subst v
  have qa : q = a := by
    apply Classical.byContradiction
    intro hNo
    have rise := fan.2.2 q vq hNo
    omega
  exact qa.symm ▸ fan

/-- Once the exceptional face is restored, all far faces still meet the
old high shore. Its one nonroot flat face is the already high B peak. -/
theorem restored_fractional_high_faces {s : Face G → Bool} {q p : Face G} {h : ℕ}
    (cut : BoundaryAt (restoreRoot r s q) (level P r) h)
    (peak : restoreRoot r s q p = !restoreRoot r s q r)
    (above : ∀ v ∈ p.val, h < level P r v)
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1) :
    ∀ g : Face G, restoreRoot r s q g = !restoreRoot r s q r →
      ∃ v ∈ g.val, highShore P r (restoreRoot r s q) h v = true := by
  classical
  let S := restoreRoot r s q
  intro g gs
  change S g = !S r at gs
  have gr : g ≠ r := by
    intro eq
    have bad : S r = !S r := eq ▸ gs
    cases b : S r <;> simp [b] at bad
  by_cases gp : g = p
  · subst g
    have len := (G.facial _ (List.mem_toFinset.mp p.property)).2
    obtain ⟨v,vp⟩ := List.exists_mem_of_length_pos (show 0 < p.val.length by omega)
    have hv := above v vp
    exact ⟨v,vp,decide_eq_true ⟨hv,peak ▸ strict_off_level cut hv.ne' vp⟩⟩
  have pos : 0 < occupancyQ P (Branch411.initial P r) g := by
    change 0 < occupancyQ P (Branch600.initial P r) g
    rw [initial_occ, slots]
    simp [gr,gp]
  apply Classical.byContradiction
  intro no
  have flat (v : Fin n) (vg : v ∈ g.val) : Branch411.initial P r v = (h : ℚ) := by
    have lb : h ≤ level P r v := by
      apply le_of_not_gt
      intro low
      have bad : S r = !S r := (low_strict_root P r cut low g vg).symm.trans gs
      cases b : S r <;> simp [b] at bad
    have ub : level P r v ≤ h := by
      apply le_of_not_gt
      intro high
      exact no ⟨v,vg,decide_eq_true ⟨high,gs ▸ strict_off_level cut high.ne' vg⟩⟩
    unfold Branch411.initial
    exact_mod_cast (le_antisymm ub lb)
  have empty := flat_occupancy P g _ (h : ℚ) flat
  linarith

/-- A negative restoration below the fractional junction cannot have
six boundary edges. Its two white exceptional centres each have two
inward neighbours. An exterior neighbour at the threshold would put
both upper branches of a two-thirds saddle in the connected old shore. -/
theorem no_negative_six_fractional_below_of_cover {s : Face G → Bool} {j m : ℕ} {u q p : Face G}
    {f : Fin n → ℚ} (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (rep : Repaired P r m u f) (cut : MissedLevel (G := G) f j s)
    (faces : ∀ g : Face G, s g = !s r ↔ ∃ x ∈ g.val, repairedHigh r f s (j+1) x = true)
    (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (pr : p ≠ r) (pq : p ≠ q)
    (peak : restoreRoot r s q p = !restoreRoot r s q r)
    (pZero : arity P r p = 0)
    (oldFaces : ∀ g : Face G, restoreRoot r s q g = !restoreRoot r s q r →
      ∃ v ∈ g.val, highShore P r (restoreRoot r s q) (j+1) v = true)
    (gain : (doubleCut_removed P r s q true).card = (doubleCut_removed P r s q false).card + 1)
    (six : boundaryLength (G := G) (highShore P r s (j+1)) = 6) : False := by
  classical
  let h := j+1
  let R := repairedHigh r f s h
  let S := restoreRoot r s q
  let O := highShore P r S h
  have sr : S r = s r := by simp [S,restoreRoot]
  obtain ⟨oldCut,same⟩ := rep.rollback_exception P r cut qh.le qs
  have sixO : boundaryLength (G := G) O = 6 := by
    change boundaryLength (G := G) (highShore P r S (j+1)) = 6
    rw [same,six]
  have peakS : s p = !s r := by
    have z := peak
    change S p = !S r at z
    rw [sr] at z
    simpa [S,restoreRoot,pq] using z
  have inHigh := repaired_peak_above P r rep pr pZero ((faces p).mp peakS)
  have pFull (v : Fin n) (vp : v ∈ p.val) : O v = true := by
    have vh := inHigh v vp
    exact decide_eq_true ⟨vh,peak ▸ strict_off_level oldCut vh.ne' vp⟩
  have whites := face_whites P r
  obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
  obtain ⟨wr,white⟩ := List.mem_filter.mp mem
  have wOld : level P r w = 0 := by
    have rad := height_of_radius P r wr
    simp [root_height,phase,white] at rad
    unfold level
    omega
  have wOff : O w = false := by simp [O,highShore,highPart,wOld]
  have oldConnected := six_shore_connected P r sixO ⟨w,wOff⟩ noThree pFull
  obtain ⟨b,bq,br⟩ := (faces q).mp qs
  have fan := exceptional_high_is_outgoing_fan P r rep qh bq br
  have posB : 0 < (doubleCut_removed P r s q false).card := by
    refine Finset.card_pos.mpr ⟨b,?_⟩
    simp [doubleCut_removed,fan.2.1,fan.1,(of_decide_eq_true br).2]
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp
    (show 1 < (doubleCut_removed P r s q true).card by omega)
  have specs {z : Fin n} (m : z ∈ doubleCut_removed P r s q true) :
      z ∈ q.val ∧ P.part z = true ∧ Strict s (!s r) z := by
    simpa [doubleCut_removed] using m
  obtain ⟨xq,xw,xp⟩ := specs hx
  obtain ⟨yq,yw,yp⟩ := specs hy
  have off {v : Fin n} (vq : v ∈ q.val) (vw : P.part v = true) : R v = false := by
    cases hR : R v
    · rfl
    · have black := (exceptional_high_is_outgoing_fan P r rep qh vq hR).1
      simp [vw] at black
  have xOff := off xq xw
  have yOff := off yq yw
  have old_to_repaired {z : Fin n} (oz : O z = true) : R z = true := by
    have orig : highShore P r s h z = true := by rw [←same]; exact oz
    obtain ⟨old,side⟩ := of_decide_eq_true orig
    have hi : (h : ℚ) < level P r z := by exact_mod_cast old
    have gt : (h : ℚ) < f z := by rcases rep.range P r z with e|e <;> unfold Branch411.initial at e <;> linarith
    exact decide_eq_true ⟨gt,side⟩
  have degree {v : Fin n} (vq : v ∈ q.val) (vw : P.part v = true) (vp : Strict s (!s r) v) :
      2 ≤ Disk.inwardDegree G R v := by
    have bv := Branch222.exceptional_white_touches_raised_black P r rep cut qh qs vq vw vp fan
    obtain ⟨e,ev,eq⟩ := Branch222.terminal_exterior_neighbor vq
    have ve := Branch222.exceptional_white_level P r rep cut qh qs vq vw vp
    have eb : e ≠ b := fun z => eq (z.symm ▸ fan.2.1)
    rcases Branch222.exceptional_external_high_or_fractional P r oldCut qh vq vw ve vp ev eq with hi|⟨a,fr⟩
    · exact Branch222.terminal_two_inward ev bv eb (old_to_repaired hi) br
    exfalso
    apply no_fractional_inside_connected_six P r oldConnected oldFaces fr ve
    intro g eg vg
    have gq : g ≠ q := fun z => eq (z ▸ eg)
    simpa [S,restoreRoot,gq,sr] using vp g vg
  have nxy : x ∉ G.neighbors y := fun adj => by
    have z := P.cross _ _ adj
    simp [xw,yw] at z
  have fmt : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ) := by
    intro e diff
    simpa only [h,Nat.cast_add,Nat.cast_one] using cut e diff
  have samePer := (rep.perimeter P r s h fmt).1
  have sixR : boundaryLength (G := G) R = 6 := by
    change boundaryLength (G := G) (repairedHigh r f s h) = 6
    rw [samePer,six]
  have inside : 3 ≤ (vertices R).card := by
    have sub : p.val.toFinset ⊆ vertices R := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,old_to_repaired (pFull z (List.mem_toFinset.mp hz))⟩
    have c := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp p.property)).1] at c
    have count := (G.facial _ (List.mem_toFinset.mp p.property)).2
    omega
  have lowW : f w < (j : ℚ)+1 := by rw [repaired_root_white_zero P r rep wr white]; positivity
  have sealed := rep.low_shore P r j s cut w lowW
  let T := vertices (fun v => !pureShore s (!s r) v)
  have cardT : 4 < T.card := root_anchor_outside P r sq wr white sealed
  have xNot : x ∉ T := by simp [T,vertices,pureShore,xp]
  have yNot : y ∉ T := by simp [T,vertices,pureShore,yp]
  have sub : insert x (insert y T) ⊆ vertices (fun v => !R v) := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl|rfl|zt
    · simp [vertices,xOff]
    · simp [vertices,yOff]
    · have zp : ¬Strict s (!s r) z := by simpa [T,vertices,pureShore] using zt
      have off : R z = false := by
        cases hR : R z
        · rfl
        · exact False.elim (zp (of_decide_eq_true hR).2)
      simp [vertices,off]
  have room := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem (by simp [xy,xNot]),Finset.card_insert_of_not_mem yNot] at room
  exact Disk.no_six_with_two_outer_vertices sixR xy nxy xOff yOff (degree xq xw xp)
    (degree yq yw yp) inside (by omega) separate noThree

theorem no_negative_six_fractional_below {s : Face G → Bool} {j m : ℕ} {u q p : Face G}
    {f : Fin n → ℚ} (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (rep : Repaired P r m u f) (cut : MissedLevel (G := G) f j s)
    (faces : ∀ g : Face G, s g = !s r ↔ ∃ x ∈ g.val, repairedHigh r f s (j+1) x = true)
    (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (pr : p ≠ r) (pq : p ≠ q)
    (peak : restoreRoot r s q p = !restoreRoot r s q r)
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1)
    (gain : (doubleCut_removed P r s q true).card = (doubleCut_removed P r s q false).card + 1)
    (six : boundaryLength (G := G) (highShore P r s (j+1)) = 6) : False := by
  obtain ⟨oldCut,_⟩ := rep.rollback_exception P r cut qh.le qs
  have peakS : s p = !s r := by simpa [restoreRoot,pq] using peak
  have pZero : arity P r p = 0 := by simp [slots]
  have inHigh := repaired_peak_above P r rep pr pZero ((faces p).mp peakS)
  exact no_negative_six_fractional_below_of_cover P r sq separate noThree rep cut faces
    qh qs pr pq peak pZero (restored_fractional_high_faces P r oldCut peak inHigh slots) gain six

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.exceptional_high_is_outgoing_fan
#print axioms HeZhang.FacialMap.Sphere.Branch330.restored_fractional_high_faces
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_negative_six_fractional_below
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_negative_six_fractional_below_of_cover
