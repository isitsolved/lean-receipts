import HeZhang.ClarPacking

namespace HeZhang.FacialMap

variable {n : Nat} {G : Map n}

def Touch (f : List (Fin n)) (x y : Fin n) := (x,y) ∈ darts f ∨ (y,x) ∈ darts f

theorem dart_iff {x y : Fin n} : y ∈ G.neighbors x ↔ ∃ f ∈ G.faces, (x,y) ∈ darts f := by
  have h := (G.embedding.mem_iff (a := (x,y))).symm
  simpa [List.mem_flatMap,List.mem_map,List.finRange,List.mem_ofFn] using h

theorem touch_adj {f : List (Fin n)} (hf : f ∈ G.faces) {x y} (h : Touch f x y) :
    y ∈ G.neighbors x := by
  rcases h with h|h
  · exact dart_iff.mpr ⟨f,hf,h⟩
  · exact G.symmetric _ _ (dart_iff.mpr ⟨f,hf,h⟩)

theorem dart_ends {f : List (Fin n)} {x y} (h : (x,y) ∈ darts f) : x ∈ f ∧ y ∈ f := by
  obtain ⟨hx,hy⟩ := List.of_mem_zip h
  refine ⟨hx,?_⟩
  simp only [darts] at h
  dsimp only [List.rotateLeft] at hy
  split at hy
  · exact hy
  · rcases List.mem_append.mp hy with h|h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h

theorem two_neighbors {f : List (Fin n)} (hf : f ∈ G.faces) {x} (hx : x ∈ f) :
    ∃ a b, a ≠ b ∧ Touch f x a ∧ Touch f x b := by
  obtain ⟨nd,len⟩ := G.facial f hf
  rcases len with len|len
  · cases f
    · simp at len
    rename_i v0 f
    cases f
    · simp at len
    rename_i v1 f
    cases f
    · simp at len
    rename_i v2 f
    cases f
    · simp at len
    rename_i v3 f
    have empty : f = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
    subst f
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx <;> subst x
    · refine ⟨v3,v1,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v0,v2,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v1,v3,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v2,v0,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
  · cases f
    · simp at len
    rename_i v0 f
    cases f
    · simp at len
    rename_i v1 f
    cases f
    · simp at len
    rename_i v2 f
    cases f
    · simp at len
    rename_i v3 f
    cases f
    · simp at len
    rename_i v4 f
    cases f
    · simp at len
    rename_i v5 f
    have empty : f = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
    subst f
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> subst x
    · refine ⟨v5,v1,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v0,v2,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v1,v3,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v2,v4,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v3,v5,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]
    · refine ⟨v4,v0,?_,Or.inr ?_,Or.inl ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        grind
      all_goals simp [darts,List.rotateLeft,List.zip]

/-- Any two incident faces at a cubic vertex share an incident edge.
Each face uses two different neighbours among the same three. -/
theorem common_edge_at_vertex {f g : List (Fin n)} (hf : f ∈ G.faces) (hg : g ∈ G.faces)
    {x} (xf : x ∈ f) (xg : x ∈ g) : ∃ y, Touch f x y ∧ Touch g x y := by
  obtain ⟨a,b,ab,fa,fb⟩ := two_neighbors hf xf
  obtain ⟨c,d,cd,gc,gd⟩ := two_neighbors hg xg
  apply Classical.byContradiction
  intro h
  have ne {i j} (fi : Touch f x i) (gj : Touch g x j) : i ≠ j :=
    fun e => h ⟨i,fi,e ▸ gj⟩
  have nd : [a,b,c,d].Nodup := by
    simp [List.nodup_cons,ab,cd,ne fa gc,ne fa gd,ne fb gc,ne fb gd]
  have bad := packing_length [a,b,c,d] (G.neighbors x) nd (by
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact touch_adj hf fa
    · exact touch_adj hf fb
    · exact touch_adj hg gc
    · exact touch_adj hg gd)
  simp [G.cubic] at bad

/-- If a label agrees across every dual edge, it is globally constant. -/
theorem dual_constant {α : Type} (label : List (Fin n) → α)
    (across : ∀ f ∈ G.faces, ∀ g ∈ G.faces, ∀ x y, Touch f x y → Touch g x y → label f = label g)
    {f g} (hf : f ∈ G.faces) (hg : g ∈ G.faces) : label f = label g := by
  have nonemptyFace {f' : List (Fin n)} (h : f' ∈ G.faces) : ∃ x, x ∈ f' := by
    cases f' with
    | nil => have := (G.facial [] h).2; simp at this
    | cons x xs => exact ⟨x,by simp⟩
  have localEq {a b} (ha : a ∈ G.faces) (hb : b ∈ G.faces) {x} (xa : x ∈ a) (xb : x ∈ b) :
      label a = label b := by
    obtain ⟨y,ya,yb⟩ := common_edge_at_vertex ha hb xa xb
    exact across a ha b hb x y ya yb
  obtain ⟨x,xf⟩ := nonemptyFace hf
  obtain ⟨y,yg⟩ := nonemptyFace hg
  have path := G.connected [] (by simp) x y (by simp) (by simp)
  have along {z} (p : Reach (fun u v => v ∈ G.neighbors u) [] x z) :
      ∀ h ∈ G.faces, z ∈ h → label f = label h := by
    induction p with
    | start => exact fun h hh xh => localEq hf hh xf xh
    | step _ uv _ ih =>
      obtain ⟨s,hs,ds⟩ := dart_iff.mp uv
      obtain ⟨us,vs⟩ := dart_ends ds
      exact fun h hh vh => (ih s hs us).trans (localEq hs hh vs vh)
  exact along path g hg yg

end HeZhang.FacialMap
#print axioms HeZhang.FacialMap.dual_constant
