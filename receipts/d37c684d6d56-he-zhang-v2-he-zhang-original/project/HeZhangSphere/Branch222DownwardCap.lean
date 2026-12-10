import HeZhangSphere.Branch222DownwardGates

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_root_zero {k t f} (rep : Repaired P r k t f) {v : Fin n}
    (vr : v ∈ r.val) (white : P.part v = true) : f v = 0 := by
  have rad := height_of_radius P r vr
  have lv : level P r v = 0 := by
    simp [phase,white,root_height] at rad
    unfold level
    omega
  have init : Branch411.initial P r v = 0 := by simp [Branch411.initial,lv]
  rcases rep.band P r 0 with none|⟨p,q,u,z,fan,arr,lu,lz,changed⟩
  · exact (none v lv).trans init
  have up := (arrival_levels P r fan arr).1
  have pmod := height_mod P r (corner p)
  simp only [phase] at pmod
  have pr : p = r := by
    by_contra ne
    obtain ⟨_,_,lt⟩ := lower_incident_center P r ne
    omega
  have vu : v ≠ u := fun eq => by simp [eq,fan.1] at white
  have vz : v ≠ z := fun eq => arr.leftOld (pr ▸ (eq ▸ vr))
  simpa [vu,vz,init] using changed v lv

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- With isolated squares, an unhit positive repaired band cannot keep
all old low corners on the root shore. The only way to evade the pure
four-cut argument is for the exceptional upper tip to be on the cut's
nonroot side. -/
theorem no_regular_covered_repaired_bond (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s)
    (faces : ∀ g, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true)
    (opposite : ∃ g, s g = !s r) (zero : charge P s (!s r) = 0)
    (many : 2 ≤ Branch330.shoreCount s (!s r) A)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) : False := by
  classical
  let R := pureShore s (!s r)
  obtain ⟨g,side⟩ := opposite
  obtain ⟨x,_,hx⟩ := (faces g).mp side
  have pure : R x = true := decide_eq_true (of_decide_eq_true hx).2
  have hs (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    apply decide_eq_false
    intro h
    have eq := h r vr
    cases br : s r <;> simp [br] at eq
  obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have lb := at_least_three_crossings (G := G) R ⟨x,pure⟩ ⟨v,hs v vr⟩
  obtain ⟨ub,h,parity⟩ := repaired_pure_parity P r rep sq cut low zero
  have four : boundaryLength (G := G) R = 4 := by
    change boundaryLength (G := G) R ≤ 4 at ub
    change boundaryLength (G := G) R = h+h at parity
    omega
  have avoid := repaired_pure_avoids P r part ac bc cc rep ra cut low zero
  obtain ⟨q,qa,qSq,cap⟩ := Disk.square_cap_of_bicolored_four part ac bc cc separated R four avoid
  rcases cap with inside|outside
  · let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r)
    have sub : T ⊆ {q} := by
      intro a ha
      obtain ⟨aa,side⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨y,ya,hy⟩ := (faces a).mp side
      have m : y ∈ Seam.vertices R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (of_decide_eq_true hy).2⟩
      rw [inside] at m
      exact Finset.mem_singleton.mpr (Subtype.ext (common_vertex_unique (cover_separates ac) aa qa ya (List.mem_toFinset.mp m)))
    have cap := (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
    change 2 ≤ T.card at many
    omega
  · have whites := face_whites P r
    obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
    obtain ⟨wr,white⟩ := List.mem_filter.mp mem
    have lowV : f w < (j : ℚ)+1 := by rw [white_root_zero P r rep wr white]; positivity
    have sealed := rep.low_shore P r j s cut w lowV
    have room := root_anchor_outside P r sq wr white sealed
    change 4 < (Seam.vertices (fun v => !R v)).card at room
    rw [outside,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,qSq] at room
    omega

theorem no_regular_repaired_bond (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {k t f} (rep : Repaired P r k t f) (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s)
    (opposite : ∃ g, s g = !s r) (zero : charge P s (!s r) = 0)
    (many : 2 ≤ Branch330.shoreCount s (!s r) A)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) : False :=
  no_regular_covered_repaired_bond P r part ac bc cc ra sq separated rep cut
    (unit_high_faces P r rep unit cut) opposite zero many low

#print axioms no_regular_repaired_bond
#print axioms no_regular_covered_repaired_bond
end HeZhang.FacialMap.Sphere.Branch222
