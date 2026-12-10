import HeZhangSphere.Parallel330AdjacentSaddle
import HeZhangSphere.Branch411FaceRepair

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411 Branch600

variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (P : Bipartition G) (o : Fin n) (white : P.part o = true)
variable {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)
include part ac bc cc qa qb qc white oi oj ij si sj

/-- A balanced bond at an original adjacent-root level can have at most one
face of the small class on its opposite shore, when that class has no holes. -/
theorem adjacent_original_bond_small_class {s : Face G → Bool} {K : ℕ}
    (old : BoundaryAt s (triangleLevel P o) K)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s i) = 0)
    (fullC : ∀ g : Face G, g.val ∈ C → ¬flatFace P o g) :
    shoreCount s (!s i) C ≤ 1 := by
  classical
  have positive : K ≠ 0 := by
    intro z
    have agree (e : Edge G) : s (left G e) = s (right G e) := by
      by_contra cross
      have h := old e cross
      have source {v : Fin n} (hv : triangleLevel P o v = K) : v = o := by
        by_contra ne
        simp [triangleLevel,ne,z] at hv
      exact unequal G e.val ((source h.1).trans (source h.2).symm)
    obtain ⟨a,sa⟩ := yes
    obtain ⟨b,sb⟩ := no
    have same := dual_connected G s agree a b
    simp [sa,sb] at same
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have root := strict_off_level old (by simp [triangleLevel] : triangleLevel P o o ≠ k+1) oi
  let b := !s i
  have ne : b ≠ s i := by unfold b; cases s i <;> decide
  have cut := band_boundary P o old
  let R := highPart (band P o) s b k
  have low {v : Fin n} (vi : v ∈ i.val) : R v = false := by
    cases e : R v
    · rfl
    · exact False.elim (ne ((of_decide_eq_true e).2 _ vi).symm)
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp i.property) oi
  have lowLarge : largeShore (fun v => !R v) :=
    ⟨x,y,by simp [low (Fold.touch_ends tx).2],by simp [low (Fold.touch_ends ty).2],xy⟩
  have nonlarge : ¬largeShore R := by
    rintro ⟨u,v,hu,hv,uv⟩
    have upper := balanced_boundary_three P o white oi oj ij si sj cut root zero
    have lower := at_least_three_crossings (G := G) R ⟨u,hu⟩ ⟨o,low oi⟩
    have three : boundaryLength (G := G) R = 3 := by
      change boundaryLength (G := G) R ≤ 3 at upper
      omega
    have lb := forcing_budget_lower part ac bc cc (Seam.complete_of_three_cut P R three ⟨u,v,hu,hv,uv⟩ lowLarge)
    have ai := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
    have bi := color_incidence G B (fun l h => part.mem_iff.mp (by simp [h])) bc
    have ci := color_incidence G C (fun l h => part.mem_iff.mp (by simp [h])) cc
    have size := part.length_eq
    simp only [List.length_append] at size
    omega
  have reaches {g : Face G} (gc : g.val ∈ C) (sg : s g = b) : ∃ v ∈ g.val, R v = true := by
    by_contra! miss
    apply fullC g gc
    have constant (v : Fin n) (vg : v ∈ g.val) : triangleLevel P o v = k+1 := by
      have vo : v ≠ o := fun eq => ne (sg.symm.trans (root g (eq ▸ vg)))
      have upper : band P o v ≤ k := le_of_not_gt (fun hi =>
        (miss v vg) (decide_eq_true ⟨hi,sg ▸ strict_off_level cut hi.ne' vg⟩))
      have lower : k ≤ band P o v := le_of_not_gt (fun lo =>
        ne (sg.symm.trans (low_center P o cut root lo g vg)))
      simpa [triangleLevel,vo,band] using le_antisymm upper lower
    intro u ug v vg
    exact (constant u ug).trans (constant v vg).symm
  apply Finset.card_le_one.mpr
  intro g hg t ht
  obtain ⟨gc,sg⟩ := (Finset.mem_filter.mp hg).2
  obtain ⟨tc,st⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨u,ug,hu⟩ := reaches gc sg
  obtain ⟨v,vt,hv⟩ := reaches tc st
  have uv : u = v := Classical.byContradiction (fun e => nonlarge ⟨u,v,hu,hv,e⟩)
  exact Subtype.ext (common_vertex_unique (cover_separates cc) gc tc ug (uv.symm ▸ vt))

/-- For a repaired profile with unit occupancy except for one double C face,
any matched missed bond crosses a selected edge of the original support.
Hence such a bond must pass through a location changed by the repair. -/
theorem adjacent_repaired_bond_crosses_old {f : Fin n → ℚ} {s : Face G → Bool} {k : ℚ}
    (M : Perfect G) (internal : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (zero : ∀ b, charge P s b = 0)
    (fullC : ∀ g : Face G, g.val ∈ C → ¬flatFace P o g)
    (c : Face G) (cm : c.val ∈ C)
    (occ : ∀ g, occupancyQ P f g = 1 + (if g = c then 1 else 0)) :
    ∃ e ∈ TriangleRoot.support P o, s (left G e) ≠ s (right G e) := by
  classical
  by_contra! missed
  have constant (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      triangleLevel P o (src G e) = triangleLevel P o (dst G e) := by
    by_contra ne
    apply cross (missed e _)
    simp [TriangleRoot.support,unit_load P o white e,ne]
  let p (v : Fin n) : ℚ := triangleLevel P o v
  obtain ⟨K,oldQ⟩ := bond_boundary_value s p yes no ct cf
    (fun e cross => congrArg (fun t : ℕ => (t : ℚ)) (constant e cross))
  obtain ⟨e,diff⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! same
    obtain ⟨a,sa⟩ := yes
    obtain ⟨b,sb⟩ := no
    have eq := dual_connected G s same a b
    simp [sa,sb] at eq
  have old : BoundaryAt s (triangleLevel P o) (triangleLevel P o (src G e)) :=
    fun d cross => ⟨Nat.cast_injective (R := ℚ) ((oldQ d cross).1.trans (oldQ e diff).1.symm),
      Nat.cast_injective (R := ℚ) ((oldQ d cross).2.trans (oldQ e diff).1.symm)⟩
  have bound := adjacent_original_bond_small_class part ac bc cc qa qb qc P o white
    oi oj ij si sj old yes no (zero _) fullC
  have hex : c.val.length = 6 := by
    have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
    have notSq : c.val.length ≠ 4 := by
      intro sq
      have pos : 0 < squares C := List.countP_pos_iff.mpr ⟨c.val,cm,by simp [sq]⟩
      omega
    omega
  obtain ⟨two,three⟩ := regular_matched_shore_sizes P part ac bc cc M internal flat yes no c cm hex occ
  have tally := (shore_counts P f c s k flat occ part ac bc cc cm (!s i)).2
  by_cases side : s c = !s i
  · rw [if_pos side] at tally
    rw [side] at three
    omega
  · rw [if_neg side] at tally
    have := two (!s i)
    omega

#print axioms adjacent_original_bond_small_class
#print axioms adjacent_repaired_bond_crosses_old
end HeZhang.FacialMap.Sphere.Branch330
