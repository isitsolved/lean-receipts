import HeZhangSphere.Branch411DoubleCutRays

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem doubleCut_root_levels {x} (xr : x ∈ r.val) : level P r x = 0 := by
  rw [level,incident_height xr]
  cases b : P.part x <;> simp [phase,b]

/-- The first two distinct white ears and one of their higher neighbors
already supply seven vertices in the complement at every positive band. -/
theorem doubleCut_low_card {t z w} (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w) (s : Face G → Bool)
    (h : ℕ) (positive : 0 < h) : 7 ≤ (vertices (fun x => !highShore P r s h x)).card := by
  classical
  obtain ⟨base,_,_,first⟩ := saddle_wedge_on_terminal_arm P r saddle a
  obtain ⟨base',_,_,second⟩ := saddle_wedge_on_terminal_arm P r saddle b
  have distinct : base ≠ base' := by
    intro eq
    subst base'
    exact diff (terminal_unique P r first second).2
  have tall : 0 < height P r (corner t) := by
    have lo := a.2.2.1
    omega
  have emptyCut : BoundaryAt (fun _ : Face G => false) (level P r) 0 := by
    intro e h; exact False.elim (h rfl)
  obtain ⟨p,g,u,z₀,trace,arr,_⟩ := doubleCut_terminal_ear P r emptyCut first (by simpa using tall)
  obtain ⟨q,l,v,z₁,trace',last,_⟩ := doubleCut_terminal_ear P r emptyCut second (by simpa using tall)
  have ne : z₀ ≠ z₁ := fun eq => distinct (doubleCut_same_ear P r trace trace' arr last eq)
  have pr : p = r := by cases trace; rfl
  have qr : q = r := by cases trace'; rfl
  have not0 : z₀ ∉ r.val := pr ▸ arr.leftOld
  have not1 : z₁ ∉ r.val := qr ▸ last.leftOld
  have hp := doubleCut_arm_height P r trace
  have hq := doubleCut_arm_height P r trace'
  have l₀ := arrival_levels P r (trace.fan P r) arr
  have l₁ := arrival_levels P r (trace'.fan P r) last
  obtain ⟨i,_,_,ti,_⟩ := two_neighbors (List.mem_toFinset.mp g.property) arr.wedge.1
  have zi := touch_adj (List.mem_toFinset.mp g.property) ti
  have iu : i ≠ u := fun eq => arr.leftNew (eq ▸ (touch_ends ti).2)
  have il : level P r i = 1 := by have := l₀.2.2.2 i zi iu; omega
  have iz₀ : i ≠ z₀ := by
    intro e
    rw [e] at il
    have := l₀.2.1
    omega
  have iz₁ : i ≠ z₁ := by
    intro e
    rw [e] at il
    have := l₁.2.1
    omega
  have ir : i ∉ r.val := fun h => by have := doubleCut_root_levels P r h; omega
  let T := insert i (insert z₀ (insert z₁ r.val.toFinset))
  have c : T.card = 7 := by
    unfold T
    rw [Finset.card_insert_of_not_mem (by simp [iz₀,iz₁,ir]),Finset.card_insert_of_not_mem (by simp [ne,not0]),
      Finset.card_insert_of_not_mem (by simpa using not1),
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1),sq]
  have sub : T ⊆ vertices (fun x => !highShore P r s h x) := by
    intro x hx
    have le : level P r x ≤ h := by
      simp only [T,Finset.mem_insert,List.mem_toFinset] at hx
      rcases hx with rfl|rfl|rfl|xroot
      · omega
      · have := l₀.2.1; omega
      · have := l₁.2.1; omega
      · have := doubleCut_root_levels P r xroot; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [highShore,highPart,not_lt_of_ge le]⟩
  exact c ▸ Finset.card_le_card sub

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- Both incoming rays exhaust the critical sites. If no outgoing ray
reaches an integer peak, a terminal saddle has three high black centers. -/
theorem doubleCut_terminal_high_card (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t z w} (saddle : 2 ≤ arity P r t) (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w)
    (noLanding : ∀ u p v, ¬Lands P r t u (.integer p v)) :
    (highs P r t false).length = 3 := by
  classical
  have oneFrac : (fractionalPeaks P r).card ≤ 1 := by
    by_contra! many
    obtain ⟨v,vcrit⟩ := two_fractional_peaks_have_critical P r part ac bc cc qa qb qc ra sq many
    have eq := double_wedge_exhausts P r sq saddle a b diff vcrit
    cases eq
  have land {u} (h : HighWedge P r t u) : ∃ v, Lands P r t u (.fractional v) := by
    obtain ⟨e,eL⟩ := Track.lands P r (Track.start saddle h)
    cases e with
    | integer p v => exact False.elim (noLanding u p v eL)
    | fractional v => exact ⟨v,eL⟩
  have oneHigh {u v} (hu : HighWedge P r t u) (hv : HighWedge P r t v) : u = v := by
    obtain ⟨x,hx⟩ := land hu
    obtain ⟨y,hy⟩ := land hv
    have xMem := Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx.peak P r⟩
    have yMem := Finset.mem_filter.mpr ⟨Finset.mem_univ y,hy.peak P r⟩
    have eq := Finset.card_le_one.mp oneFrac x xMem y yMem
    subst y
    exact (hx.unique_origin P r hy).2
  have cap := caps P r t
  have whiteHigh : 0 < (highs P r t true).length := by
    apply Nat.pos_of_ne_zero
    intro zero
    have two : 2 ≤ (highs P r t false).length := by unfold arity at saddle; omega
    have high_list := (G.facial _ (List.mem_toFinset.mp t.property)).1.filter
      (fun x => (P.part x == false) && decide (height P r (corner t) < height P r (center x)))
    have le : 1 < (highs P r t false).toFinset.card := by
      rw [List.toFinset_card_of_nodup (show (highs P r t false).Nodup from high_list)]
      omega
    obtain ⟨x,mx,y,my,xy⟩ := Finset.one_lt_card.mp le
    have wedge {u} (mem : u ∈ (highs P r t false).toFinset) : HighWedge P r t u := by
      obtain ⟨uq,black,high⟩ := (high_mem P r).mp (List.mem_toFinset.mp mem)
      refine ⟨black,uq,high,?_⟩
      intro v tv
      have wh : P.part v = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) tv),black]
      have vq := (touch_ends tv).2
      have ne := radial_ne P r vq
      by_contra! h
      have hit := (high_mem P r (q := t)).mpr ⟨vq,wh,by omega⟩
      simp [List.length_eq_zero_iff.mp zero] at hit
    exact xy (oneHigh (wedge mx) (wedge my))
  unfold arity at saddle
  omega

/-- The remaining terminal geometry gives three distinct high old
vertices in a missed cut at every earlier band. -/
theorem doubleCut_high_card (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t z w} (saddle : 2 ≤ arity P r t) (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w)
    (noLanding : ∀ u p v, ¬Lands P r t u (.integer p v)) {s h}
    (cut : BoundaryAt s (level P r) h) (opposite : s t = !s r)
    (lower : 6*h < height P r (corner t)) : 3 ≤ (vertices (highShore P r s h)).card := by
  classical
  have three := doubleCut_terminal_high_card P r part ac bc cc qa qb qc ra sq saddle a b diff noLanding
  let T := (highs P r t false).toFinset
  have c : T.card = 3 := by
    unfold T
    rw [List.toFinset_card_of_nodup]
    · exact three
    · exact ((G.facial _ (List.mem_toFinset.mp t.property)).1.filter _)
  have sub : T ⊆ vertices (highShore P r s h) := by
    intro v vm
    obtain ⟨vt,_,ht⟩ := (high_mem P r).mp (List.mem_toFinset.mp vm)
    have rem := height_mod P r (corner t)
    simp only [phase] at rem
    have hi : h < level P r v := by unfold level; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true ⟨hi,opposite ▸ strict_off_level cut hi.ne' vt⟩⟩
  exact c ▸ Finset.card_le_card sub

/-- The genuine double-terminal missed bond in the isolated-square case
cannot have a six-edge old upper boundary. -/
theorem doubleCut_no_six (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {k t f z w} (rep : Repaired P r k t f)
    (saddle : 2 ≤ arity P r t) (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w)
    (noLanding : ∀ u p v, ¬Lands P r t u (.integer p v))
    (unit : ∀ g, occupancyQ P f g ≤ 1) {s j} (cut : MissedLevel (G := G) f j s)
    (lower : 6*(j+1) < height P r (corner t)) (zero : charge P s (!s r) = 0)
    (six : boundaryLength (G := G) (highShore P r s (j+1)) = 6) : False := by
  classical
  have same := (rep.perimeter P r s (j+1) (by
    intro e hg; simpa only [Nat.cast_add,Nat.cast_one] using cut e hg)).1
  have substantial : 6 ≤ boundaryLength (G := G) (repairedHigh r f s (j+1)) := by rw [same,six]
  obtain ⟨q,qh,qs⟩ := repaired_cut_has_exception P r part ac bc cc ra sq separate rep unit cut zero substantial
  obtain ⟨bound,sameOld⟩ := rep.rollback_exception P r cut qh qs
  obtain ⟨opposite,count⟩ := doubleCut_rollback_ears P r rep sq saddle a b diff cut lower (by omega) zero qh qs
  have inside := doubleCut_high_card P r part ac bc cc qa qb qc ra sq saddle a b diff noLanding bound opposite lower
  have outside := doubleCut_low_card P r sq saddle a b diff (restoreRoot r s q) (j+1) (by omega)
  have noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun v => !S v) := by
    rintro ⟨R,e,l,u⟩
    exact three_boundary_small part ac bc cc qa qb qc R e ⟨l,u⟩
  obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r (restoreRoot r s q) (j+1)).card by omega)
  obtain ⟨uc,ul,_⟩ := (Finset.mem_filter.mp um).2
  obtain ⟨vc,vl,_⟩ := (Finset.mem_filter.mp vm).2
  have noAdj : u ∉ G.neighbors v := fun adj => by have cross := P.cross _ _ adj; simp [uc,vc] at cross
  have off (x : Fin n) (xl : level P r x = j+1) : highShore P r (restoreRoot r s q) (j+1) x = false := by
    simp [highShore,highPart,xl]
  exact Disk.no_six_with_two_outer_vertices (sameOld ▸ six) uv noAdj (off u ul) (off v vl)
    (Disk.ear_has_two_high P r sq bound um vm uv) (Disk.ear_has_two_high P r sq bound vm um uv.symm)
    inside outside separate noThree

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_no_six
