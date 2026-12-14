import Profile
set_option autoImplicit false
namespace MW

def exactJ (ds : List Int) : Test := fun x => x=ds

theorem nonzero {ds : List Int} {h} (e : excursion h ds) : ∀ d ∈ ds, d≠0 := by
  induction ds generalizing h with
  | nil => simp
  | cons x ds ih =>
    rw [excursion] at e
    simpa using And.intro e.1 (ih e.2.2)

theorem row_only {p : Path} {n i} {ds} (g : Good n p) (e : jumps p=ds) (u : mu p=i) :
    excursion 0 ds ∧ n=i+1+gain ds ∧ ds.length ≤ i+1 := by
  subst ds
  have x := (jump_walk p 0).mp g.2.2
  have y := budget p
  have z := bounds p
  have := List.length_pos_iff.mpr g.1
  have gn := g.2.1
  unfold mu at u
  exact ⟨x,by omega,by omega⟩

theorem closedH (ds : List Int) (n i j : Nat) (l : j≤i)
    (e : excursion 0 ds) (v : n=i+1+gain ds) :
    H (exactJ ds) n i j = if ds.length=j ∨ ds.length=j+1 then bin i j else 0 := by
  have f := (facet_count (exactJ ds) n i j).image slots (by
    intro p q a b s
    exact slots_inj ((maximal_iff _ _).mp a.2.2.1) ((maximal_iff _ _).mp b.2.2.1)
      a.1.1 b.1.1 (Eq.trans a.2.1 (Eq.symm b.2.1)) s)
  have im : ∀ s, Image slots (Facet (exactJ ds) n i j) s ↔
      Mask i j s ∧ (ds.length=j ∨ ds.length=j+1) := by
    intro s
    constructor
    · rintro ⟨p,⟨_,r,t,a,b⟩,rfl⟩
      have m := slots_stats p ((maximal_iff _ _).mp t)
      unfold exactJ at r
      subst ds
      unfold Mask
      omega
    · rintro ⟨⟨a,b⟩,d⟩
      obtain ⟨p,h,t,u,r⟩ := realize s ds (nonzero e) (by omega)
      have m := slots_stats p t
      rw [u] at m
      have c := budget p
      have w := c.2.2 t
      rw [r] at c
      have hp := List.length_pos_iff.mpr h
      unfold val at m
      refine ⟨p,⟨⟨h,by omega,by rw [jump_walk,r]; exact e⟩,r,(maximal_iff _ _).mpr t,
        by unfold val; omega,by omega⟩,u.symm⟩
  have c := f.congr im
  split
  · rename_i h
    exact (c.congr (Q:=Mask i j) (by simp [h])).unique (masks i j)
  · rename_i h
    exact c.unique (zero (by simp [h]))

theorem symbin (i k) (v : k≤i) : bin i (i-k) = bin i k := by
  have p := factored (i-k) k
  have q := factored k (i-k)
  rw [Nat.sub_add_cancel v] at p
  rw [Nat.add_sub_of_le v] at q
  apply Nat.mul_right_cancel (Nat.mul_pos (fac_pos k) (fac_pos (i-k)))
  calc
    _ = bin i (i-k)*fac (i-k)*fac k := by ac_rfl
    _ = _ := by rw [p,← Nat.mul_assoc,q]

theorem bundle (i j k : Nat) (a : k≤j) (b : j≤i) :
    bin i k * bin (i-k) (i-j) = bin i j * bin j k := by
  have z := nest i j k a b
  rw [symbin i k (by omega),symbin i j b] at z
  rw [show i-j=i-k-(j-k) by omega,symbin (i-k) (j-k) (by omega),Nat.mul_comm]
  exact z

theorem delta (m r : Nat) (g : Nat → Nat) :
    ((List.range m).map fun k => if r=k then g k else 0).sum =
      if r<m then g r else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split <;> split <;> split <;> grind

theorem delta_bin (i j r : Nat) :
    ((List.range (j+1)).map fun k => if r=k then bin i j*bin j k else 0).sum =
    bin i j*bin j r := by
  rw [delta]
  split
  · rfl
  · rw [bin_out j r (by omega),Nat.mul_zero]

theorem closedF (ds : List Int) (n i j : Nat) (l : j≤i)
    (e : excursion 0 ds) (v : n=i+1+gain ds) :
    F (exactJ ds) n i j = bin i j * bin (j+1) ds.length := by
  rw [positive _ _ _ _ l]
  let g := fun k => bin i j * bin j k
  have p : ∀ k ∈ List.range (j+1), H (exactJ ds) n i k * bin (i-k) (i-j) =
      (if ds.length=k then g k else 0) + (if ds.length=k+1 then g k else 0) := by
    intro k h
    have := List.mem_range.mp h
    rw [closedH ds n i k (by omega) e v]
    unfold g
    split <;> simp only [bundle i j k (by omega) l,Nat.zero_mul] <;> grind
  rw [List.map_congr_left p]
  have add (L : List Nat) (a b : Nat → Nat) :
      (L.map fun k => a k + b k).sum = (L.map a).sum + (L.map b).sum := by
    induction L <;> simp_all only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
  rw [add]
  unfold g
  rw [delta_bin]
  cases ds.length with
  | zero =>
    have z (L : List Nat) : (L.map fun _ => 0).sum = (0:Nat) := by induction L <;> simp_all
    simp [bin_zero,z]
  | succ r =>
    simp only [Nat.succ.injEq]
    rw [delta_bin,bin,Nat.mul_add,Nat.add_comm]

theorem profile_counts (ds : List Int) (n i j : Nat) (l : j≤i) :
    (excursion 0 ds ∧ n=i+1+gain ds ∧ ds.length≤i+1 →
      Counts (WFace (exactJ ds) n i j) (bin i j * bin (j+1) ds.length) ∧
      Counts (WFacet (exactJ ds) n i j)
        (if ds.length=j ∨ ds.length=j+1 then bin i j else 0)) ∧
    (¬(excursion 0 ds ∧ n=i+1+gain ds ∧ ds.length≤i+1) →
      Counts (WFace (exactJ ds) n i j) 0 ∧ Counts (WFacet (exactJ ds) n i j) 0) := by
  constructor
  · rintro ⟨e,v,_⟩
    exact ⟨(word_faces _ _ _ _).num (closedF ds n i j l e v),
      (word_facets _ _ _ _).num (closedH ds n i j l e v)⟩
  intro t
  constructor
  · apply zero
    rintro _ ⟨g,p,rfl,r,u,_⟩
    exact t (row_only ((dyck_iff _ _).mp g) r u)
  · apply zero
    rintro _ ⟨g,z,p,rfl,r,v,_⟩
    apply t
    apply row_only ((dyck_iff _ _).mp g) r
    rw [mu,(budget p).2.2 ((avoids_iff p).mp z)]
    exact (coordinates p 0 0).1.symm.trans v
end MW
