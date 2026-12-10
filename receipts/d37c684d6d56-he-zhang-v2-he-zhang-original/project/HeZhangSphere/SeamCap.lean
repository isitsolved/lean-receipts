import HeZhangSphere.SeamBudget

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

/-- The complementary shore is a single center with three square faces. -/
def squareCap (G : Map n) (R : Fin n → Bool) :=
  ∃ o, (∀ z, R z = false ↔ z = o) ∧ ∀ g : Face G, o ∈ g.val → g.val.length = 4

noncomputable def capStrip (cap : squareCap G R) (d : Gate G R) : Strip d := by
  apply Classical.choice
  obtain ⟨o,only,sq⟩ := cap
  have dart : (x d,y d) ∈ darts (f d).val := (faceOf_eq G (d := d.val)).mp rfl
  have yo := (only _).mp (y_out d)
  have four := sq (f d) (yo ▸ (dart_ends dart).2)
  obtain ⟨l,perm,dp⟩ := start_at_dart (by omega) dart
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by have le := perm.length_eq; simp at le; omega : l.length = 2)
  have nd := perm.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp (f d).property)).1
  simp at nd
  have inSide {z : Fin n} (zy : y d ≠ z) : R z = true := by
    cases h : R z with
    | true => rfl
    | false => exact False.elim (zy (yo.trans ((only _).mp h).symm))
  have ay : y d ∈ G.neighbors a := G.symmetric _ _ (dart_iff.mpr
    ⟨_,List.mem_toFinset.mp (f d).property,dp.mem_iff.mp (by simp [darts,List.rotateLeft,List.zip])⟩)
  let nxt : Gate G R := ⟨dartOf G ay,mem_crossings.mpr ⟨inSide (by tauto),y_out d⟩⟩
  exact ⟨⟨nxt,b,none,perm,dp,inSide (by tauto),by simp,fun _ => rfl⟩⟩

theorem singleton_boundary (o : Fin n) :
    boundaryLength (G := G) (fun v => decide (v ≠ o)) = 3 := by
  let singleton (v : Fin n) := decide (v = o)
  have eq : (fun v => decide (v ≠ o)) = fun v => !singleton v := by funext v; by_cases h : v = o <;> simp [h,singleton]
  rw [eq,reverse_boundary]
  have sub : crossings (G := G) singleton = Finset.univ.filter (fun d : Dart G => d.val.1 = o) := by
    ext d
    rw [mem_crossings]
    simp [singleton]
    exact fun h eq => unequal G d (h.trans eq.symm)
  change (crossings (G := G) singleton).card = 3
  rw [sub]
  have card := Fintype.card_congr (starEquiv G o)
  rwa [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple o).1,G.cubic] at card

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.capStrip
