import HeZhangSphere.Branch330Triangle
import HeZhangSphere.CutLevel

namespace HeZhang.FacialMap.Sphere.Branch330
open Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- A constant can be subtracted from a vertex potential without changing
the occupancy of any face, since every face has equally many black and white vertices. -/
private theorem shift (f : Fin n → ℚ) (k : ℚ) (g : Face G) :
    occupancyQ P (fun x => f x - k) g = occupancyQ P f g := by
  have eq : Branch411.boundaryLoad P (fun x => f x-k) g = Branch411.boundaryLoad P f g := by
    unfold Branch411.boundaryLoad
    congr 1
    apply List.map_congr_left
    intro d _; split <;> ring
  rw [Branch222.boundary_occupancy,Branch222.boundary_occupancy] at eq
  linarith

private theorem class_total (f : Fin n → ℚ) (X : List (List (Fin n)))
    (actual : ∀ l ∈ X, l ∈ G.faces) (cov : CoversOnce X) :
    (∑ g : Face G, if g.val ∈ X then occupancyQ P f g else 0) = ∑ x, signedValue P f x := by
  classical
  have face (g : Face G) : occupancyQ P f g =
      ∑ x : Fin n, if x ∈ g.val then signedValue P f x else 0 := by
    rw [←Finset.sum_filter]
    have sets : Finset.univ.filter (fun x => x ∈ g.val) = g.val.toFinset := by ext; simp
    rw [sets,List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp g.property)).1]; rfl
  simp_rw [face,Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨l,lx,xl⟩ := List.mem_flatten.mp (cov.mem_iff.mpr (List.mem_finRange x))
  let g : Face G := ⟨l,List.mem_toFinset.mpr (actual l lx)⟩
  have unique (q : Face G) : q.val ∈ X ∧ x ∈ q.val ↔ q = g :=
    ⟨fun m => Subtype.ext (common_vertex_unique (cover_separates cov) m.1 lx m.2 xl),fun e => e.symm ▸ ⟨lx,xl⟩⟩
  simp_rw [←ite_and,unique]
  simp

private noncomputable def restrictSide (f : Fin n → ℚ) (k : ℚ) (s : Face G → Bool) (b : Bool) (x : Fin n) : ℚ := by
  classical exact if Strict s b x then f x-k else 0

/-- On a bond of boundary value k, summing occupancies of the X faces on
one shore gives the same signed vertex sum for every actual CoversOnce class. -/
theorem shore_sum (f : Fin n → ℚ) (k : ℚ) (s : Face G → Bool) (b : Bool)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (X : List (List (Fin n))) (actual : ∀ l ∈ X, l ∈ G.faces) (cov : CoversOnce X) :
    (∑ g : Face G, if g.val ∈ X ∧ s g = b then occupancyQ P f g else 0) =
      ∑ x, signedValue P (restrictSide f k s b) x := by
  classical
  let u := restrictSide f k s b
  have bounds : BoundaryAt s (fun x => if f x = k then 0 else 1) 0 := by
    intro e cross; simp [(flat e cross).1,(flat e cross).2]
  have value (g : Face G) (x : Fin n) (xg : x ∈ g.val) :
      u x = if s g = b then f x-k else 0 := by
    by_cases lv : f x = k
    · simp [u,restrictSide,lv]
    have pure := strict_off_level bounds (x := x) (by simp [lv]) xg
    by_cases sb : s g = b
    · simp [u,restrictSide,sb,sb ▸ pure]
    · simp [u,restrictSide,sb,show ¬Strict s b x from fun h => sb (h g xg)]
  have occ (g : Face G) : occupancyQ P u g = if s g = b then occupancyQ P f g else 0 := by
    by_cases sb : s g = b
    · rw [if_pos sb,←shift P f k g]; unfold occupancyQ; congr 1
      apply List.map_congr_left; intro x xg
      unfold signedValue; rw [value g x xg,if_pos sb]
    · rw [if_neg sb]; unfold occupancyQ
      have m : g.val.map (signedValue P u) = g.val.map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left; intro x xg
        unfold signedValue; simp [value g x xg,sb]
      simp [m,List.map_const']
  have total := class_total P u X actual cov
  simp_rw [occ,←ite_and] at total
  exact total

noncomputable def shoreCount (s : Face G → Bool) (b : Bool) (X : List (List (Fin n))) :=
  (Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = b)).card

/-- Every level cut of a filled regular fractional support has equal A and B
counts on each shore. The shore containing c has exactly one fewer C face. -/
theorem shore_counts (f : Fin n → ℚ) (c : Face G) (s : Face G → Bool) (k : ℚ)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (occ : ∀ g, occupancyQ P f g = 1 + if g = c then 1 else 0)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (cm : c.val ∈ C) (b : Bool) :
    shoreCount s b A = shoreCount s b B ∧
    shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0) := by
  classical
  have sum (X : List (List (Fin n))) (actual : ∀ l ∈ X, l ∈ G.faces) (cov : CoversOnce X) :
      (shoreCount s b X : ℚ) + (if c.val ∈ X ∧ s c = b then 1 else 0) =
      ∑ x, signedValue P (restrictSide f k s b) x := by
    rw [←shore_sum P f k s b flat X actual cov]
    simp_rw [occ]
    have per (g : Face G) :
        (if g.val ∈ X ∧ s g = b then (1:ℚ)+(if g = c then 1 else 0) else 0) =
        (if g.val ∈ X ∧ s g = b then 1 else 0) + (if g = c then if c.val ∈ X ∧ s c = b then 1 else 0 else 0) := by
      by_cases eq : g = c
      · subst g; split_ifs <;> norm_num
      · simp [eq]
    simp_rw [per]
    simp [shoreCount,Finset.sum_add_distrib,Finset.sum_boole]
  have a := sum A (fun l h => part.mem_iff.mp (by simp [h])) ac
  have d := sum B (fun l h => part.mem_iff.mp (by simp [h])) bc
  have z := sum C (fun l h => part.mem_iff.mp (by simp [h])) cc
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have ca : c.val ∉ A := fun h => nd.2.2 _ (List.mem_append_left _ h) _ cm rfl
  have cb : c.val ∉ B := fun h => nd.2.2 _ (List.mem_append_right _ h) _ cm rfl
  simp [ca] at a; simp [cb] at d
  refine ⟨by exact_mod_cast a.trans d.symm,?_⟩
  by_cases sc : s c = b <;> simp [sc,cm] at z ⊢ <;> exact_mod_cast a.trans z.symm

/-- Every positively occupied face on a constant-level bond sees an actual
strict vertex at a different potential. This also applies to either shore
of a mixed construction after its occupancy has been repaired. -/
theorem occupied_strict {f : Fin n → ℚ} {s : Face G → Bool} {k : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (g : Face G) (pos : 0 < occupancyQ P f g) :
    ∃ x ∈ g.val, Strict s (s g) x ∧ f x ≠ k := by
  classical
  have bound : BoundaryAt s (fun x => if f x = k then 0 else 1) 0 :=
    fun e cross => by simp [(flat e cross).1,(flat e cross).2]
  by_contra! h
  have zero (x) (xg : x ∈ g.val) : signedValue P (fun v => f v-k) x = 0 := by
    have same : f x = k := by
      by_contra ne
      exact ne (h x xg (strict_off_level bound (x := x) (by simp [ne]) xg))
    simp [signedValue,same]
  rw [←shift P f k g] at pos
  unfold occupancyQ at pos
  rw [List.map_congr_left zero] at pos
  simp [List.map_const'] at pos

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.shore_counts
#print axioms HeZhang.FacialMap.Sphere.Branch330.occupied_strict
