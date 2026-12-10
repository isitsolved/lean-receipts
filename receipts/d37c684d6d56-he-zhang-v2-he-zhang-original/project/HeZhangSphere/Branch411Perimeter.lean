import HeZhangSphere.Branch411Bottom

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def repairedLevel (f : Fin n → ℚ) (v : Fin n) :=
  if f v = initial P r v then level P r v else level P r v + 1

theorem Repaired.cast_level {k t f} (rep : Repaired P r k t f) (v : Fin n) :
    (repairedLevel P r f v : ℚ) = f v := by
  rcases rep.range P r v with h|h
  · simp [repairedLevel,h,initial]
  · have ne : f v ≠ initial P r v := by linarith
    simp [repairedLevel,ne,h,initial]

private theorem Repaired.monotone {k t f} (rep : Repaired P r k t f) {x y}
    (adj : y ∈ G.neighbors x) (black : P.part x = false) : repairedLevel P r f y ≤ repairedLevel P r f x := by
  let d := dartOf G adj
  obtain ⟨e,eq⟩ := (orientations G).surjective d
  have nn (e) : 0 ≤ load P f e := by rcases (rep.invariants P r).2.2 e with h|h <;> rw [h] <;> decide
  suffices h : ((repairedLevel P r f y : ℕ) : ℚ) ≤ repairedLevel P r f x by exact_mod_cast h
  rw [rep.cast_level P r _,rep.cast_level P r _]
  cases e with
  | inl e =>
    have a := congrArg (fun u : Dart G => u.val.1) eq
    have b := congrArg (fun u : Dart G => u.val.2) eq
    change src G e = x at a; change dst G e = y at b
    simpa [load,a,b,black] using nn e
  | inr e =>
    have a := congrArg (fun u : Dart G => u.val.1) eq
    have b := congrArg (fun u : Dart G => u.val.2) eq
    change dst G e = x at a; change src G e = y at b
    simpa [load,a,b,P.cross _ _ adj,black] using nn e

/-- Comparing perimeters requires comparing the actual chosen components.
A pair newly above the threshold belongs simultaneously to the chosen
shore or simultaneously to its complement; its two spins cancel. -/
theorem Repaired.perimeter {k t f} (rep : Repaired P r k t f) (s : Face G → Bool) (h : ℕ)
    (cut : ∀ d : Edge G, s (left G d) ≠ s (right G d) →
        f (src G d) = (h : ℚ) ∧ f (dst G d) = (h : ℚ)) :
    boundaryLength (G := G) (repairedHigh r f s h) = boundaryLength (G := G) (highShore P r s h) ∧
      (3 : ℤ) ∣ (boundaryLength (G := G) (repairedHigh r f s h) : ℤ) := by
  let N := repairedHigh r f s h
  let O := highShore P r s h
  let L := repairedLevel P r f
  let S := fun x => Strict s (!s r) x
  have high {v} : (h < L v) ↔ (h : ℚ) < f v := by rw [←rep.cast_level P r]; exact_mod_cast Iff.rfl
  have cut' : BoundaryAt s L h := by
    intro e diff
    obtain ⟨a,b⟩ := cut e diff
    exact ⟨by exact_mod_cast (rep.cast_level P r _).trans a,by exact_mod_cast (rep.cast_level P r _).trans b⟩
  have off {v} (gt : (h : ℚ) < f v) {g : Face G} (vg : v ∈ g.val) := strict_off_level cut' (high.mpr gt).ne' vg
  have oldHi {v} (gt : h < level P r v) : (h : ℚ) < f v := by
    have lt : (h : ℚ) < level P r v := by exact_mod_cast gt
    rcases rep.range P r v with z|z <;> unfold initial at z <;> linarith
  have massN := component_mass_of_order P L (fun _ _ adj black => rep.monotone P r adj black) (h+1) N
    (fun x hx => high.mpr (of_decide_eq_true hx).1) (fun x y hx xy hy => by
      obtain ⟨g,_,_,xg,yg,_⟩ := edge_faces xy
      have side := (of_decide_eq_true hx).2 g xg
      exact decide_eq_true ⟨high.mp hy,side ▸ off (high.mp hy) yg⟩)
  have massO := component_mass P r (h+1) O (fun _ hx => (of_decide_eq_true hx).1) (fun x y hx xy hy => by
      obtain ⟨g,_,_,xg,yg,_⟩ := edge_faces xy
      have side := (of_decide_eq_true hx).2 g xg
      exact decide_eq_true ⟨hy,side ▸ off (oldHi hy) yg⟩)
  have same {v} (agree : level P r v = h → f v = initial P r v) : N v = O v := by
    have rel : (h : ℚ) < f v ↔ h < level P r v := by
      refine ⟨?_,oldHi⟩
      intro gt
      by_contra nh
      rcases lt_or_eq_of_le (Nat.le_of_not_gt nh) with lt|eq
      · have le : (level P r v : ℚ) + 1 ≤ h := by exact_mod_cast lt
        rcases rep.range P r v with a|a <;> unfold initial at a <;> linarith
      · rw [agree eq] at gt; simp [initial,eq] at gt
    simp [N,O,repairedHigh,highShore,highPart,rel]
  have continuous : (∑ v, if N v then spin P v else 0) = ∑ v, if O v then spin P v else 0 := by
    rcases rep.band P r h with allOld|⟨p,q,u,z,fan,ar,lu,lz,band⟩
    · exact Finset.sum_congr rfl (fun v _ => by rw [same (allOld v)])
    have uz : u ≠ z := unequal G (dartOf G ar.across)
    have hu := band u lu
    have hz := band z lz
    simp [lu,lz,initial] at hu hz
    obtain ⟨g,_,_,ug,zg,_⟩ := edge_faces ar.across
    have su := off (v := u) (by linarith : (h : ℚ) < f u) ug
    have sz := off (v := z) (by linarith : (h : ℚ) < f z) zg
    have sameSide : S u ↔ S z := ⟨fun l a ha => (sz a ha).trans (l g ug),fun l a ha => (su a ha).trans (l g zg)⟩
    let extra : Fin n → ℤ := fun v => (if v = u ∧ S u then 1 else 0) - (if v = z ∧ S u then 1 else 0)
    have values (v) : (if N v then spin P v else 0) = (if O v then spin P v else 0) + extra v := by
      by_cases vu : v = u
      · subst v; by_cases sU : S u <;> simp_all [N,O,extra,repairedHigh,highShore,highPart,spin,fan.1,S]
      by_cases vz : v = z
      · subst v; by_cases sU : S u <;> simp_all [N,O,extra,repairedHigh,highShore,highPart,spin,ar.wedge.2.1,S]
      have eq := same (v := v) (fun l => by simpa [vu,vz] using band v l)
      simp [eq,extra,vu,vz]
    simp_rw [values,Finset.sum_add_distrib]
    have nil : ∑ v, extra v = 0 := by by_cases inc : S u <;> simp [extra,inc,Finset.sum_sub_distrib]
    rw [nil,add_zero]
  rw [continuous] at massN
  exact ⟨by exact_mod_cast massN.symm.trans massO,⟨_,massN.symm⟩⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.perimeter
