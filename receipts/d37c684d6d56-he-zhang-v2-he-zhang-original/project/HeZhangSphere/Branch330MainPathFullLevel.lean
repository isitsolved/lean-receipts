import HeZhangSphere.Branch330MainPathThreshold
import HeZhangSphere.SixCovered
import HeZhangSphere.SeamForcing

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Seam
variable {n : ℕ} {G : Map n}

/-- The integer level selected by actual corner heights is an
unmodified level cut on the shared centroids of every crossing edge. -/
theorem full_level_boundary (P : Bipartition G) (r : Face G) (h : ℕ) (pos : 0 < h) :
    BoundaryAt (fun g : Face G => decide (6*h ≤ height P r (corner g))) (level P r) (h-1) := by
  classical
  have compare {a b : Face G} {x : Fin n} (xa : x ∈ a.val) (xb : x ∈ b.val)
      (lo : height P r (corner a) < 6*h) (hi : 6*h ≤ height P r (corner b)) :
      level P r x = h-1 := by
    have ar := height_of_radius P r xa
    have br := height_of_radius P r xb
    have am := height_mod P r (corner a)
    have bm := height_mod P r (corner b)
    cases p : P.part x <;> simp [phase,p] at ar br am bm <;> unfold level <;> omega
  intro e diff
  have l : left G e ∈ sides e := by simp [sides]
  have r' : right G e ∈ sides e := by simp [sides]
  obtain ⟨al,bl⟩ := side_contains l
  obtain ⟨ar,br⟩ := side_contains r'
  by_cases lo : height P r (corner (left G e)) < 6*h
  · have hi : 6*h ≤ height P r (corner (right G e)) := by
      by_cases hr : 6*h ≤ height P r (corner (right G e))
      · exact hr
      · simp [not_le_of_gt lo,hr] at diff
    exact ⟨compare al ar lo hi,compare bl br lo hi⟩
  · have hi := le_of_not_gt lo
    have hr : height P r (corner (right G e)) < 6*h := by
      by_cases hl : 6*h ≤ height P r (corner (right G e))
      · simp [hi,hl] at diff
      · exact lt_of_not_ge hl
    exact ⟨compare ar al hr hi,compare br bl hr hi⟩

private theorem no_three_of_330 {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0) :
    ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v) := by
  rintro ⟨R,cut,a,b⟩
  obtain ⟨P⟩ := bipartition G
  have low := forcing_budget_lower part ac bc cc (Seam.complete_of_three_cut P R cut a b)
  have ia := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have ib := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have ic := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  omega

private theorem not_face_subset {a b : Face G} (ne : a ≠ b) :
    ¬∀ v ∈ a.val, v ∈ b.val := by
  classical
  intro sub
  have len := (G.facial _ (List.mem_toFinset.mp a.property)).2
  obtain ⟨x,xm⟩ := List.exists_mem_of_length_pos (l := a.val) (by omega)
  obtain ⟨e,_,es⟩ := incident_dual_edge xm (sub x xm) ne
  have all (v : Fin n) (va : v ∈ a.val) : v ∈ ({src G e,dst G e} : Finset (Fin n)) := by
    obtain ⟨d,dv,ds⟩ := incident_dual_edge va (sub v va) ne
    have de := sides_injective (ds.trans es.symm)
    have h : atVertex v e := de ▸ dv
    simp [Finset.mem_insert,Finset.mem_singleton,eq_comm,atVertex] at h ⊢
    exact h
  have le := Finset.card_le_card (s := a.val.toFinset) (t := {src G e,dst G e})
    (fun v hv => all v (List.mem_toFinset.mp hv))
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp a.property)).1] at le
  have ub : ({src G e,dst G e} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  omega

/-- An entire high disk strictly between source and peak has nonzero
strict-side charge. The proof uses only the two root fans and the
three- and four-edge classifications on the underlying map. -/
theorem full_level_charge_ne_zero (P : Bipartition G) (r p : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {h : ℕ} (h2 : 2 ≤ h) (hp : 6*(h+1) ≤ height P r (corner p)) :
    charge P (fun g : Face G => decide (6*h ≤ height P r (corner g))) true ≠ 0 := by
  classical
  let s (g : Face G) := decide (6*h ≤ height P r (corner g))
  let R (v : Fin n) := decide (h ≤ level P r v)
  have root : s r = false := by simp [s,root_height,show ¬6*h ≤ 0 by omega]
  have strict (v : Fin n) (hv : h ≤ level P r v) : Strict s true v := by
    intro g vg
    have rad := height_of_radius P r vg
    have rem := height_mod P r (corner g)
    apply decide_eq_true
    unfold level at hv
    cases pv : P.part v <;> simp [phase,pv] at rad rem <;> omega
  have shore : highShore P r s (h-1) = R := by
    funext v
    by_cases hv : h ≤ level P r v
    · have hk : h-1 < level P r v := by omega
      simp [highShore,highPart,root,R,hv,hk,strict v hv]
    · have hk : ¬h-1 < level P r v := by omega
      simp [highShore,highPart,root,R,hv,hk]
  have pHigh (v : Fin n) (vp : v ∈ p.val) : R v = true := by
    have rad := height_of_radius P r vp
    apply decide_eq_true
    unfold level
    cases c : P.part v <;> simp [phase,c] at rad <;> omega
  have rLow (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    have low := incident_height (P := P) vr
    apply decide_eq_false
    unfold level
    cases c : P.part v <;> simp [phase,c] at low <;> omega
  have inside : 4 ≤ (vertices R).card := by
    have sub : p.val.toFinset ⊆ vertices R := by
      intro v vm
      exact Finset.mem_filter.mpr ⟨by simp,pHigh _ (List.mem_toFinset.mp vm)⟩
    have size := Finset.card_le_card sub
    have len := (G.facial _ (List.mem_toFinset.mp p.property)).2
    rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp p.property)).1] at size
    omega
  have outside : 4 ≤ (vertices (fun v => !R v)).card := by
    have sub : r.val.toFinset ⊆ vertices (fun v => !R v) := by
      intro v vm
      simp [vertices,rLow _ (List.mem_toFinset.mp vm)]
    have size := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp r.property)).1,sq] at size
    exact size
  have wide : 3 ≤ boundaryLength (G := G) R := by
    obtain ⟨u,_,hu,_,_⟩ := Disk.large_of_card (show 2 ≤ (vertices R).card by omega)
    obtain ⟨v,_,hv,_,_⟩ := Disk.large_of_card (show 2 ≤ (vertices (fun v => !R v)).card by omega)
    exact at_least_three_crossings R ⟨u,hu⟩ ⟨v,by simpa using hv⟩
  have noThree := no_three_of_330 part ac bc cc qa qb qc
  have neThree : boundaryLength (G := G) R ≠ 3 :=
    fun ht => noThree ⟨R,ht,Disk.large_of_card (R := R) (by omega),Disk.large_of_card (R := fun v => !R v) (by omega)⟩
  intro balanced
  have zero : charge P s (!s r) = 0 := by simpa [root,s] using balanced
  have cut := full_level_boundary P r h (by omega)
  have ub := balanced_short_boundary P r sq cut zero
  rw [shore] at ub
  have mass := layer_disk_mass P r h
  change _ = (boundaryLength (G := G) R : ℤ) at mass
  have six : boundaryLength (G := G) (highShore P r s (h-1)) = 6 := by rw [shore]; omega
  obtain ⟨q,_,qh,inc,_⟩ := Disk.cap_of_balanced_six P r sq cut zero (by omega) six sep noThree
  have ne : p ≠ q := by
    intro e
    have low := e ▸ hp
    omega
  exact not_face_subset ne (fun v vp => inc v (by change highShore P r s (h-1) v = true; rw [shore]; exact pHigh v vp))

/-- In a separated map, a missed cut of the augmented main path must
leave some faces of its cutoff layer on each side. -/
theorem LayerLinks.failure_in_proper_layer {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (fail : ¬ forcing G (primalEdges G path.arcs)) :
    ∃ (t : ℕ) (j : Fin k), 4 ≤ t ∧ t+3 ≤ d.faces.length-1 ∧
      (∀ g : Face G, path.suffix t g = true ↔ 6*(j.val+1) < height P r (corner g) ∨
        (g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val)) ∧
      (∃ g ∈ (d.opened j).faces, (path.rank g).val = t) ∧
      (∃ g ∈ (d.opened j).faces, (path.rank g).val < t) ∧
      ∀ b, charge P (path.suffix t) b = 0 := by
  obtain ⟨t,j,t0,tm,cut,tip,zero⟩ := d.failure_in_one_layer path orient rank part ac bc cc qa qc fail
  refine ⟨t,j,t0,tm,cut,tip,?_,zero⟩
  exact Classical.byContradiction (fun no => by
    have all (g : Face G) (gm : g ∈ (d.opened j).faces) : t ≤ (path.rank g).val :=
      le_of_not_gt (fun lt => no ⟨g,gm,lt⟩)
    have eq : path.suffix t = fun g : Face G => decide (6*(j.val+1) ≤ height P r (corner g)) := by
      funext g
      rw [Bool.eq_iff_iff]
      rw [cut]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (lt|⟨m,_⟩)
        · exact lt.le
        · exact ((d.opened j).complete g |>.mp m).ge
      · intro ge
        rcases eq_or_lt_of_le ge with same|lt
        · have m := (d.opened j).complete g |>.mpr same.symm
          exact Or.inr ⟨m,all g m⟩
        · exact Or.inl lt
    by_cases jr : j.val = 0
    · obtain ⟨_,_,_,root,_⟩ := d.spanning_list
      let f := d.faces[1]'(by omega)
      have fr : (path.rank f).val = 1 := rank _ _
      have rootNat : (path.rank r).val = 0 := by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at root
        exact (congrArg (fun g => (path.rank g).val) (Option.some.inj root)).symm.trans (rank _ _)
      have f0 : f ≠ r := by intro e; rw [e,rootNat] at fr; omega
      have h := height_mod P r (corner f)
      simp [phase] at h
      have h0 : height P r (corner f) ≠ 0 := fun low => f0 (d.rootOnly f low)
      have hi : 6*(j.val+1) ≤ height P r (corner f) := by omega
      have bad : path.suffix t f = true := by rw [eq]; exact decide_eq_true hi
      simp [EndPath.suffix,fr] at bad
      omega
    · have hj : 2 ≤ j.val+1 := by omega
      have pk := d.peakLevel
      have jle := j.isLt
      have hp : 6*(j.val+1+1) ≤ height P r (corner p) := by omega
      exact full_level_charge_ne_zero P r p part ac bc cc qa qb qc sq sep hj hp (eq ▸ zero true))

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.full_level_boundary
#print axioms HeZhang.FacialMap.Sphere.Branch330.full_level_charge_ne_zero
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.failure_in_proper_layer
