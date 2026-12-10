import HeZhangSphere.FourStrip

namespace HeZhang.FacialMap.Sphere.Disk
variable {n : ℕ} {G : Map n}

/-- The last vertex of a rotated list is joined by a dart to its first.
This applies to the last segment of either side of a cut. -/
private theorem close_mem {V : Type} (x : V) (pre : List V) (y : V) :
    (y,x) ∈ darts (x :: pre ++ [y]) := by
  have p : (x :: pre ++ [y]).rotateLeft 1 = (pre ++ [y]) ++ [x] := by
    have h : 1 < (x :: pre ++ [y]).length := by simp
    simp [List.rotateLeft,not_le.mpr h,Nat.mod_eq_of_lt h]
  rw [darts,p]
  have chain (u : V) (l : List V) : (y,x) ∈ (u :: l ++ [y]).zip (l ++ [y,x]) := by
    induction l generalizing u with
    | nil => simp [List.zip]
    | cons v ls ih =>
      simpa only [List.cons_append,List.zip_cons_cons,List.mem_cons] using Or.inr (ih v)
  simpa only [List.append_assoc,List.singleton_append] using chain x pre

theorem two_inside_arc {R : Fin n → Bool} {f : Face G}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (mixed : f ∈ mixedFaces G R) (two : sectors R f = 2) :
    ∃ u v : Fin n, u ≠ v ∧ Touch f.val u v ∧
      ∀ x, x ∈ f.val ∧ R x = true ↔ x = u ∨ x = v := by
  obtain ⟨⟨x,y⟩,hd,rx,ry⟩ := mixed_iff_exit.mp mixed
  obtain ⟨os,is,p,ds,lo,hi⟩ := arcs_of_exit count hd rx ry
  have h := sectors_of_arcs p rx ry lo hi
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (show is.length = 1 by omega)
  subst is
  have nd := p.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp f.property)).1
  have ne : x ≠ z := fun h => (List.nodup_cons.mp (show (x :: (y::os) ++ [z]).Nodup from nd)).1
    (by simp [h])
  have edge : (z,x) ∈ darts f.val := ds.mem_iff.mp (close_mem x (y::os) z)
  refine ⟨x,z,ne,Or.inr edge,fun a => ?_⟩
  rw [←p.mem_iff]
  constructor
  · rintro ⟨m,r⟩
    simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|h|rfl
    · exact Or.inl rfl
    · simp [ry] at r
    · simp [lo _ h] at r
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨by simp,rx⟩
    · exact ⟨by simp,hi _ (by simp)⟩

theorem one_inside_endpoint {R : Fin n → Bool} {f : Face G} (one : sectors R f = 1) :
    ∃ u : Fin n, ∀ v, v ∈ f.val ∧ R v = true ↔ v = u := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp one
  exact ⟨u,fun v => by
    have h := Finset.ext_iff.mp hu v
    simpa [and_comm] using h⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.two_inside_arc
