import HeZhangSphere.Branch330MainPath

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

theorem LayerLinks.cstar_faces_decompose {P Q : Bipartition G} {r p : Face G} {k : ℕ}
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
theorem LayerLinks.cstar_layer_arc_order {P Q : Bipartition G} {r p : Face G} {k : ℕ}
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
    obtain ⟨first,last,split⟩ := d.cstar_faces_decompose j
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
theorem LayerLinks.cstar_layer_tail_rank {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) {g : Face G} (gmem : g ∈ (d.opened j).faces) :
    (path.rank g).val ≤ (path.rank (tail Q (d.removed j))).val := by
  obtain ⟨first,last,split⟩ := d.cstar_faces_decompose j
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
theorem LayerLinks.cstar_layer_entries_order {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) :
    ∃ offset : ℕ, ∀ i (hi : i < (d.opened j).faces.length),
      (path.rank (d.opened j).faces[i]).val = offset+i := by
  obtain ⟨first,last,split⟩ := d.cstar_faces_decompose j
  refine ⟨first.length,fun i hi => ?_⟩
  obtain ⟨h,eq⟩ := index_append_layer split i hi
  exact (congrArg (fun a => (path.rank a).val) eq).symm.trans (rank _ h)

theorem LayerLinks.cstar_layer_head_rank {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) {g : Face G} (gmem : g ∈ (d.opened j).faces) :
    (path.rank (head Q (d.removed j))).val ≤ (path.rank g).val := by
  obtain ⟨offset,r⟩ := d.cstar_layer_entries_order path rank j
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp gmem
  have start := (d.opened j).first
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at start
  have head := (congrArg (fun g => (path.rank g).val) (Option.some.inj start)).symm.trans (r 0 (by omega))
  have other := (congrArg (fun g => (path.rank g).val) eq).symm.trans (r i hi)
  omega

end HeZhang.FacialMap.Sphere.Branch330
