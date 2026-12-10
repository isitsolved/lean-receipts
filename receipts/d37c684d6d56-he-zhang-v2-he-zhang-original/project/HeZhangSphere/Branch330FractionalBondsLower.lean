import HeZhangSphere.Branch330FractionalCut
import HeZhangSphere.Branch222DownwardCap
import HeZhangSphere.Branch330SmallShore

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
open private no_three_class_counts from HeZhangSphere.Branch330SmallShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
theorem repaired_root_white_zero {k u f} (rep : Repaired P r k u f) {v : Fin n}
    (vr : v ∈ r.val) (white : P.part v = true) : f v = 0 := by
  have rad := height_of_radius P r vr
  have lv : level P r v = 0 := by simp [phase,white,root_height] at rad; unfold level; omega
  have init : Branch411.initial P r v = 0 := by simp [Branch411.initial,lv]
  rcases rep.band P r 0 with flat|⟨p,q,b,w,fan,arr,lb,lw,chg⟩
  · exact (flat v lv).trans init
  have low := (arrival_levels P r fan arr).1
  have pmod := height_mod P r (corner p)
  simp only [phase] at pmod
  have pr : p = r := by
    by_contra ne
    obtain ⟨_,_,lt⟩ := lower_incident_center P r ne
    omega
  have vb : v ≠ b := fun eq => by simp [eq,fan.1] at white
  have vw : v ≠ w := fun eq => arr.leftOld (pr ▸ (eq ▸ vr))
  simpa [vb,vw,init] using chg v lv

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- Each shore of an actually matched omission uses at least two faces
of the large colour when the face counts differ only by the anchor load. -/
theorem fractional_matched_shore_many {F : Fin n → ℚ} {s : Face G → Bool} {k : ℚ}
    (M : Perfect G) (internal : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = k ∧ F (dst G e) = k)
    (occ : ∀ g : Face G, 0 < occupancyQ P F g) (c : Face G)
    (tally : ∀ b, shoreCount s b A = shoreCount s b B ∧
      shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0))
    (b : Bool) (nonempty : ∃ g : Face G, s g = b) : 2 ≤ shoreCount s b A := by
  classical
  by_contra! small
  obtain ⟨g,sg⟩ := nonempty
  obtain ⟨v,_,pure,_⟩ := occupied_strict P cut g (occ g)
  rw [sg] at pure
  have equal := tally b
  exact no_three_class_counts part ac bc cc pure (internal b v pure)
    (by omega) (by omega) (by split_ifs at equal <;> omega)

/-- If every old low corner stays on the root side, the lower band
cannot be a balanced missed cut with two far-side A faces. -/
theorem no_regular_fractional_below (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G) {k u f} (rep : Repaired P r k u f) {s j}
    (cut : MissedLevel (G := G) f j s)
    (faces : ∀ g : Face G, s g = !s r ↔
      ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) : False := by
  classical
  let R := pureShore s (!s r)
  have hit (g : Face G) (side : s g = !s r) : ∃ x ∈ g.val, R x = true := by
    obtain ⟨x,xg,hx⟩ := (faces g).mp side
    exact ⟨x,xg,decide_eq_true (of_decide_eq_true hx).2⟩
  let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r)
  change 2 ≤ T.card at many
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨x,_,xp⟩ := hit g (Finset.mem_filter.mp hg).2.2
  have whites := face_whites P r
  obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
  obtain ⟨wr,white⟩ := List.mem_filter.mp mem
  have lowV : f w < (j : ℚ)+1 := by rw [repaired_root_white_zero P r rep wr white]; positivity
  have sealed := rep.low_shore P r j s cut w lowV
  have room : 4 < (vertices (fun v => !R v)).card :=
    root_anchor_outside P r sq wr white sealed
  have outside : ∃ v, R v = false := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (vertices (fun v => !R v)).card by omega)
    simpa [vertices] using (show ∃ a, a ∈ vertices (fun v => !R v) from ⟨v,hv⟩)
  have lb := at_least_three_crossings (G := G) R ⟨x,xp⟩ outside
  obtain ⟨ub,d,parity⟩ := Branch222.repaired_pure_parity P r rep sq cut low zero
  have four : boundaryLength (G := G) R = 4 := by
    change boundaryLength (G := G) R ≤ 4 at ub
    change boundaryLength (G := G) R = d+d at parity
    omega
  have avoid := Branch222.repaired_pure_avoids P r part ac bc cc rep ra cut low zero
  obtain ⟨q,qa,qSq,inside|outside⟩ :=
    Disk.square_cap_of_bicolored_four part ac bc cc separated R four avoid
  · have sub : T ⊆ {q} := by
      intro a ha
      obtain ⟨aa,side⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨y,ya,hy⟩ := hit a side
      have m : y ∈ vertices R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
      rw [inside] at m
      exact Finset.mem_singleton.mpr
        (Subtype.ext (common_vertex_unique (cover_separates ac) aa qa ya (List.mem_toFinset.mp m)))
    have cap := (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
    omega
  · rw [outside,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,qSq] at room
    omega

/-- A matched missed band below the fractional junction contains the
unique exceptional old low corner of its outward rhombus. -/
theorem fractional_below_active_corner {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g) (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G) {s : Face G → Bool} {j : ℕ}
    (low : j+1 < level P r x) (bd : MissedLevel (G := G) F j s)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A) :
    ∃ (u : Face G) (m : ℕ) (f : Fin n → ℚ),
      Repaired P r m u f ∧ MissedLevel (G := G) f j s ∧
      (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true) ∧
      ∃ (p q : Face G) (b w : Fin n), Fan P r p b ∧ Arrival P r p b q w ∧
        height P r (corner q) = 6*(j+1) ∧ s q = !s r ∧
        (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → g ≠ q → s g = s r) := by
  classical
  obtain ⟨u,m,f,rep,cut,faces⟩ := fractional_below_faces P r data full occ low bd
  have wrong := no_regular_fractional_below P r part ac bc cc ra sq separated rep cut faces zero many
  rcases rep.low_exception P r j s cut with all|⟨p,q,b,w,fan,arr,qh,_,_,rest⟩
  · exact False.elim (wrong all)
  have active : s q = !s r := by
    by_contra h
    have same : s q = s r := by cases qs : s q <;> cases rs : s r <;> simp_all
    apply wrong
    intro g gh
    by_cases eq : g = q
    · exact eq ▸ same
    · exact rest g gh eq
  exact ⟨u,m,f,rep,cut,faces,p,q,b,w,fan,arr,qh,active,rest⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_matched_shore_many
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_regular_fractional_below
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_below_active_corner
