import HeZhangSphere.DiskComponents
import HeZhangSphere.Branch330AdjacentTouch
import HeZhangSphere.Branch330Regions

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
include part ac bc cc qa qb qc

private theorem adjacent_high_three_impossible (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3)
    (inside : largeShore R) (outside : largeShore (fun x => !R x)) : False := by
  have lb := forcing_budget_lower part ac bc cc (Seam.complete_of_three_cut P R three inside outside)
  have a := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
  have b := color_incidence G B (fun l h => part.mem_iff.mp (by simp [h])) bc
  have c := color_incidence G C (fun l h => part.mem_iff.mp (by simp [h])) cc
  have length := part.length_eq
  simp only [List.length_append] at length
  omega

/-- A high side with at most six crossing edges and at least three vertices
cannot reach two separated strict regions of the original distance. -/
theorem adjacent_high_two_regions (P : Bipartition G) (R : Fin n → Bool)
    (width : boundaryLength (G := G) R ≤ 6) (outside : ∃ x, R x = false)
    (size : 3 ≤ (Seam.vertices R).card) (D : Site G → Prop)
    (high : ∀ x, R x = true → D (center x))
    {u v : Fin n} (ru : R u = true) (rv : R v = true)
    (separate : ¬Via D (center u) (center v)) : False := by
  have disc : ¬(Disk.shoreGraph G R).Preconnected := by
    intro conn
    have traverse {a b : {x : Fin n // R x = true}} (walk : (Disk.shoreGraph G R).Walk a b) :
        Via D (center a.val) (center b.val) := by
      induction walk with
      | @nil a => exact ⟨high _ a.property,.refl⟩
      | @cons a b _ adj _ ih =>
        exact ⟨high _ a.property,(Relation.ReflTransGen.single
          ⟨Spoke.across adj,high _ a.property,high _ b.property⟩).trans ih.2⟩
    obtain ⟨walk⟩ := conn ⟨u,ru⟩ ⟨v,rv⟩
    exact separate (traverse walk)
  rcases Disk.six_components R width outside disc with two|⟨T,len,t,nt⟩
  · omega
  · exact adjacent_high_three_impossible part ac bc cc qa qb qc P T len t nt

/-- The two non-mate black neighbours on the first arm and one high
neighbour on the second suffice to exclude a missed high bond of width six. -/
theorem adjacent_high_separated_ports (P : Bipartition G) (R : Fin n → Bool)
    (width : boundaryLength (G := G) R ≤ 6) (outside : ∃ x, R x = false)
    (D : Site G → Prop) (high : ∀ x, R x = true → D (center x))
    {u u' v : Fin n} (ru : R u = true) (ru' : R u' = true) (rv : R v = true)
    (uu' : u ≠ u') (same : Via D (center u) (center u'))
    (separate : ¬Via D (center u) (center v)) : False := by
  classical
  have uv : u ≠ v := fun h => separate ⟨high u ru,h ▸ .refl⟩
  have u'v : u' ≠ v := fun h => separate (h ▸ same)
  have inc : ({u,u',v} : Finset (Fin n)) ⊆ Seam.vertices R := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [Seam.vertices,ru,ru',rv]
  have count := Finset.card_le_card inc
  have distinct : u ∉ ({u',v} : Finset (Fin n)) := by simp [uu',uv]
  rw [Finset.card_insert_of_not_mem distinct,Finset.card_pair u'v] at count
  exact adjacent_high_two_regions part ac bc cc qa qb qc P R width outside (by omega) D high ru rv separate

/-- A narrow missed high shore always violates the charge equation, provided
the far faces are exactly the faces hit by the high shore. -/
theorem adjacent_high_narrow (P : Bipartition G) (R : Fin n → Bool)
    {s : Face G → Bool} {c : Bool} (width : boundaryLength (G := G) R ≤ 3)
    (outside : largeShore (fun x => !R x)) (nonempty : ∃ g, s g = c)
    (hit : ∀ g : Face G, s g = c ↔ ∃ v ∈ g.val, R v = true)
    (balanced : charge P s c = 0) : False := by
  obtain ⟨g,sg⟩ := nonempty
  obtain ⟨u,_,ru⟩ := (hit g).mp sg
  have out : ∃ x, R x = false := by
    obtain ⟨x,_,hx,_,_⟩ := outside
    exact ⟨x,by simpa using hx⟩
  have lb := at_least_three_crossings (G := G) R ⟨u,ru⟩ out
  have three : boundaryLength (G := G) R = 3 := by omega
  have single {v : Fin n} (rv : R v = true) : v = u := by
    by_contra diff
    exact adjacent_high_three_impossible part ac bc cc qa qb qc P R three ⟨v,u,rv,ru,diff⟩ outside
  have faces (g : Face G) : s g = c ↔ u ∈ g.val := by
    rw [hit g]
    exact ⟨fun ⟨v,vg,rv⟩ => single rv ▸ vg,fun ug => ⟨u,ug,ru⟩⟩
  have z := facial_shore_charge (P := P) u s c faces
  rw [balanced] at z
  cases h : P.part u <;> simp [h] at z

#print axioms adjacent_high_two_regions
#print axioms adjacent_high_separated_ports
#print axioms adjacent_high_narrow
end HeZhang.FacialMap.Sphere.Branch330
