import HeZhangSphere.Branch222RelayConstruction
import HeZhangSphere.Branch330MatchedBond
import HeZhangSphere.Branch330Shore

namespace HeZhang.FacialMap.Sphere.Branch222
open Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G)

theorem unit_shore_counts (f : Fin n → ℚ) (s : Face G → Bool) (h : ℚ)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (unit : ∀ g, occupancyQ P f g = 1)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (b : Bool) :
    shoreCount s b A = shoreCount s b B ∧ shoreCount s b A = shoreCount s b C := by
  classical
  have count (X : List (List (Fin n))) (cov : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces) :
      (shoreCount s b X : ℚ) = ∑ v, signedValue P (fun x => if Strict s b x then f x-h else 0) v := by
    -- Use the common shore sum with its defining potential left implicit.
    have eq := shore_sum P f h s b flat X inside cov
    simp only [unit,Finset.sum_boole,shoreCount] at eq
    exact eq
  have a := count A ac (fun l hl => part.mem_iff.mp (by simp [hl]))
  have b' := count B bc (fun l hl => part.mem_iff.mp (by simp [hl]))
  have c := count C cc (fun l hl => part.mem_iff.mp (by simp [hl]))
  exact ⟨by exact_mod_cast a.trans b'.symm,by exact_mod_cast a.trans c.symm⟩

private theorem strict_edge_needs_two {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {s : Face G → Bool} {b : Bool} {x y : Fin n} (xp : Strict s b x) (yp : Strict s b y) (xy : x ≠ y)
    (a : shoreCount s b A ≤ 1) (b' : shoreCount s b B ≤ 1) (c : shoreCount s b C ≤ 1) : False := by
  classical
  have unique (X : List (List (Fin n))) (cov : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces)
      (one : shoreCount s b X ≤ 1) (g : Face G) (gx : g.val ∈ X) (xg : x ∈ g.val) : y ∈ g.val := by
    obtain ⟨l,lx,yl⟩ := List.mem_flatten.mp (cov.mem_iff.mpr (List.mem_finRange y))
    let d : Face G := ⟨l,List.mem_toFinset.mpr (inside l lx)⟩
    let H := Finset.univ.filter (fun q : Face G => q.val ∈ X ∧ s q = b)
    have sub : ({g,d} : Finset _) ⊆ H := by
      intro q h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Finset.mem_filter.mpr ⟨by simp,gx,xp _ xg⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_filter.mpr ⟨by simp,lx,yp _ yl⟩
    have card := (Finset.card_le_card sub).trans one
    by_cases eq : g = d
    · exact eq.symm ▸ yl
    · simp [eq] at card
  apply xy
  apply starFaces_unique
  intro g hg
  have xg := (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨by simp,?_⟩
  have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  rcases List.mem_append.mp mem with ab|hc
  · rcases List.mem_append.mp ab with ha|hb
    · exact unique A ac (fun l h => part.mem_iff.mp (by simp [h])) a g ha xg
    · exact unique B bc (fun l h => part.mem_iff.mp (by simp [h])) b' g hb xg
  · exact unique C cc (fun l h => part.mem_iff.mp (by simp [h])) c g hc xg

/-- The obstruction furnished by a unit potential has at least two
faces in each color on both shores. Its witness is an actual perfect
matching preserving the pure vertices on each shore. -/
theorem unit_missed_bond {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) {f : Fin n → ℚ}
    (bin : Binary P f) (unit : ∀ g, occupancyQ P f g = 1)
    (failure : ¬forcing G (primalEdges G (support P f))) :
    ∃ (M : Perfect G) (s : Face G → Bool) (h : ℚ),
      (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      ∀ b, 2 ≤ shoreCount s b A ∧ shoreCount s b A = shoreCount s b B ∧ shoreCount s b A = shoreCount s b C := by
  classical
  have nn (e : Edge G) : 0 ≤ load P f e := by rcases bin e with h|h <;> simp [h]
  obtain ⟨M,s,h,yes,no,ct,cf,flat,zero,match'⟩ := matched_level_bond P f nn failure
  refine ⟨M,s,h,yes,no,ct,cf,flat,zero,match',?_⟩
  intro b
  have counts := unit_shore_counts P f s h flat unit part ac bc cc b
  refine ⟨?_,counts⟩
  obtain ⟨g,gb⟩ : ∃ g, s g = b := by cases b <;> assumption
  obtain ⟨x,_,xp,_⟩ := occupied_strict P flat g (by simp [unit])
  rw [gb] at xp
  have xy : x ≠ M.mate x := by
    intro eq
    have h := M.adjacent x
    rw [←eq] at h
    exact (G.simple x).2 h
  by_cases enough : 2 ≤ shoreCount s b A
  · exact enough
  have few : shoreCount s b A ≤ 1 := by omega
  have fewB : shoreCount s b B ≤ 1 := counts.1 ▸ few
  have fewC : shoreCount s b C ≤ 1 := counts.2 ▸ few
  exact False.elim (strict_edge_needs_two part ac bc cc xp (match' b x xp) xy few fewB fewC)

/-- On any missed cut of the toggled support, an original selected edge
crosses exactly when it was removed by one of the three actual relays. -/
theorem relay_crossing {r : Face G} {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
    selected P r e ↔ e ∈ ab ∨ e ∈ bc ∨ e ∈ ca := by
  classical
  have zero : load P f e = 0 := by obtain ⟨a,b⟩ := flat e cross; simp [load,a,b]
  have eq := loads e
  rw [zero] at eq
  unfold initial at eq
  rw [height_load] at eq
  by_cases sel : selected P r e <;> by_cases aa : e ∈ ab <;> by_cases bb : e ∈ bc <;> by_cases cc : e ∈ ca <;>
    norm_num [toggle,toggleWeight,sel,aa,bb,cc] at eq ⊢

#print axioms unit_missed_bond
#print axioms relay_crossing
end HeZhang.FacialMap.Sphere.Branch222
