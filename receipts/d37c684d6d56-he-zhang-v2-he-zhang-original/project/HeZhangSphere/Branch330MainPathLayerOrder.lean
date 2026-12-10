import HeZhangSphere.Branch330MainPath

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

theorem LayerLinks.faces_decompose {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (j : Fin k) :
    ∃ first last : List (Face G), d.faces = first ++ (d.opened j).faces ++ last := by
  let pieces := List.ofFn (fun i : Fin k => (d.opened i).faces)
  have mem : (d.opened j).faces ∈ pieces := List.mem_ofFn.mpr ⟨j,rfl⟩
  obtain ⟨left,right,split⟩ := List.mem_iff_append.mp mem
  refine ⟨[r] ++ left.flatten,right.flatten ++ [p],?_⟩
  change [r] ++ pieces.flatten ++ [p] = _
  simp [split,List.append_assoc]

private theorem index_append_layer {α : Type} {l first mid last : List α}
    (split : l = first ++ mid ++ last) (i : ℕ) (hi : i < mid.length) :
    ∃ h : first.length+i < l.length, l[first.length+i] = mid[i] := by
  have h₁ : first.length+i < (first ++ mid).length := by simp; omega
  have h₂ : first.length+i < (first ++ mid ++ last).length := by simp; omega
  refine ⟨by rwa [split],?_⟩
  rw [List.getElem_of_eq split,List.getElem_append_left h₁,List.getElem_append_right (by omega : first.length ≤ first.length+i)]
  simp

/-- Any positive layer arc is a successive pair in the whole path or
is the single arc removed to open that layer. -/
theorem LayerLinks.layer_arc_order {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (reg : ∀ f : Face G, f ∈ (d.opened j).faces → arity P r f = 1)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    {a b : Face G} (arc : MainLayerArc P Q r (j.val+1) a b) :
    (path.rank b).val = (path.rank a).val+1 ∨
      (tail Q (d.removed j) = a ∧ head Q (d.removed j) = b) := by
  classical
  obtain ⟨e,ep,ea,eb⟩ := arc
  have aLevel := positive_arc_layer P r _ ep a (ea ▸ main_tail_side Q e)
  have aMem := (d.opened j).complete a |>.mpr aLevel
  have ports₀ := regular_layer_ports P r (reg a aMem) aLevel
  have ports : ∃! e : Edge G, 0 < load P (layerPotential P r (j.val+1)) e ∧ tail Q e = a := by
    rcases orient with rfl|rfl
    · exact ports₀.1
    · simpa using ports₀.2
  obtain ⟨i,hi,ai⟩ := List.mem_iff_getElem.mp aMem
  by_cases more : i+1 < (d.opened j).faces.length
  · have next := List.chain'_iff_get.mp (d.opened j).chain i
      (by omega : i < (d.opened j).faces.length-1)
    obtain ⟨f,fp,tf,hf⟩ := next
    have fa : tail Q f = a := tf.trans ai
    have fe := ports.unique ⟨fp,fa⟩ ⟨ep,ea⟩
    have bi : (d.opened j).faces[i+1] = b := hf.symm.trans ((congrArg (head Q) fe).trans eb)
    obtain ⟨first,last,split⟩ := d.faces_decompose j
    obtain ⟨ha,nga⟩ := index_append_layer split i hi
    obtain ⟨hb,ngb⟩ := index_append_layer split (i+1) more
    have aR := (congrArg (fun g => (path.rank g).val) (nga.trans ai)).symm.trans (rank _ ha)
    have bR := (congrArg (fun g => (path.rank g).val) (ngb.trans bi)).symm.trans (rank _ hb)
    exact Or.inl (by omega)
  · have ne : (d.opened j).faces ≠ [] := by intro eq; simp [eq] at hi
    have last := (d.opened j).last
    rw [List.getLast?_eq_getLast ne,List.getLast_eq_getElem] at last
    have idx : (d.opened j).faces.length-1 = i := by omega
    subst i
    have rta : tail Q (d.removed j) = a := (Option.some.inj last).symm.trans ai
    have re := ports.unique ⟨rem,rta⟩ ⟨ep,ea⟩
    exact Or.inr ⟨rta,(congrArg (head Q) re).trans eb⟩

/-- The rank of the last face of an opened layer is maximal within it. -/
theorem LayerLinks.layer_tail_rank {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) {g : Face G} (gmem : g ∈ (d.opened j).faces) :
    (path.rank g).val ≤ (path.rank (tail Q (d.removed j))).val := by
  obtain ⟨first,last,split⟩ := d.faces_decompose j
  obtain ⟨i,hi,gi⟩ := List.mem_iff_getElem.mp gmem
  have ne : (d.opened j).faces ≠ [] := by intro e; simp [e] at hi
  have ending := (d.opened j).last
  rw [List.getLast?_eq_getLast ne,List.getLast_eq_getElem] at ending
  obtain ⟨hg,gg⟩ := index_append_layer split i hi
  obtain ⟨he,ge⟩ := index_append_layer split ((d.opened j).faces.length-1) (by omega)
  have gRank := (congrArg (fun a => (path.rank a).val) (gg.trans gi)).symm.trans (rank _ hg)
  have eRank := (congrArg (fun a => (path.rank a).val) (ge.trans (Option.some.inj ending))).symm.trans (rank _ he)
  omega

/-- The earlier and later of two faces in one opened layer are separated
by the same number of positions locally and in the whole path. -/
theorem LayerLinks.layer_entries_order {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) :
    ∃ offset : ℕ, ∀ i (hi : i < (d.opened j).faces.length),
      (path.rank (d.opened j).faces[i]).val = offset+i := by
  obtain ⟨first,last,split⟩ := d.faces_decompose j
  refine ⟨first.length,fun i hi => ?_⟩
  obtain ⟨h,eq⟩ := index_append_layer split i hi
  exact (congrArg (fun a => (path.rank a).val) eq).symm.trans (rank _ h)

theorem MainLayerArc.head_unique {P Q : Bipartition G} {r : Face G} {h : ℕ}
    {a b c : Face G} (orient : Q = P ∨ Q = reverseMainOrientation P)
    (reg : arity P r a = 1) (lev : height P r (corner a) = 6*h)
    (ab : MainLayerArc P Q r h a b) (ac : MainLayerArc P Q r h a c) : b = c := by
  obtain ⟨e,ep,ea,eb⟩ := ab
  obtain ⟨f,fp,fa,fc⟩ := ac
  have rule := regular_layer_ports P r reg lev
  have ex : ∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = a := by
    rcases orient with rfl|rfl
    · exact rule.1
    · simpa using rule.2
  have ef := ex.unique ⟨ep,ea⟩ ⟨fp,fa⟩
  exact eb.symm.trans ((congrArg (head Q) ef).trans fc)

theorem LayerLinks.layer_head_rank {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) {g : Face G} (gmem : g ∈ (d.opened j).faces) :
    (path.rank (head Q (d.removed j))).val ≤ (path.rank g).val := by
  obtain ⟨offset,r⟩ := d.layer_entries_order path rank j
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp gmem
  have start := (d.opened j).first
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at start
  have head := (congrArg (fun g => (path.rank g).val) (Option.some.inj start)).symm.trans (r 0 (by omega))
  have other := (congrArg (fun g => (path.rank g).val) eq).symm.trans (r i hi)
  omega

theorem LayerLinks.layer_before_tail {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (ne : tail Q (d.removed j) ≠ head Q (d.removed j)) :
    ∃ g ∈ (d.opened j).faces, (path.rank (tail Q (d.removed j))).val = (path.rank g).val+1 ∧
      MainLayerArc P Q r (j.val+1) g (tail Q (d.removed j)) := by
  let l := (d.opened j).faces
  have nl : l ≠ [] := by
    intro eq
    have h := (d.opened j).first
    change l.head? = _ at h
    simp [eq] at h
  have two : 2 ≤ l.length := by
    by_cases h : l.length = 1
    · obtain ⟨a,only⟩ := List.length_eq_one_iff.mp h
      have hd := (d.opened j).first
      have tl := (d.opened j).last
      change l.head? = _ at hd
      change l.getLast? = _ at tl
      rw [only] at hd tl
      exact (ne ((Option.some.inj tl).symm.trans (Option.some.inj hd))).elim
    · have pos := List.length_pos_of_ne_nil nl
      omega
  let i := l.length-2
  have hi : i < l.length-1 := by dsimp [i]; omega
  have hi' : i < l.length := by omega
  have hj : i+1 < l.length := by omega
  have step := List.chain'_iff_get.mp (d.opened j).chain i hi
  have e := (d.opened j).last
  change l.getLast? = _ at e
  rw [List.getLast?_eq_getLast nl,List.getLast_eq_getElem] at e
  have e' : l[l.length-1]? = some (tail Q (d.removed j)) := by
    rw [List.getElem?_eq_getElem (by omega : l.length-1 < l.length)]
    exact e
  have stepIndex : i+1 = l.length-1 := by dsimp [i]; omega
  have endpoint : l[i+1]? = some (tail Q (d.removed j)) := by rw [stepIndex]; exact e'
  rw [List.getElem?_eq_getElem hj] at endpoint
  let a := l[i]
  have b : l[i+1] = tail Q (d.removed j) := Option.some.inj endpoint
  obtain ⟨offset,h⟩ := d.layer_entries_order path rank j
  have atA : (path.rank a).val = offset+i := h i hi'
  have atB := (congrArg (fun g => (path.rank g).val) b).symm.trans (h _ hj)
  exact ⟨a,List.getElem_mem hi',by omega,b ▸ step⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.layer_arc_order
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.layer_tail_rank
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.layer_entries_order
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.layer_before_tail
