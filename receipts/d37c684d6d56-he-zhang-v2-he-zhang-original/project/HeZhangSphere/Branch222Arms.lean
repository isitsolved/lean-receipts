import HeZhangSphere.Branch600Repair
import HeZhangSphere.Branch222Residue

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))

include proper in
/-- A center moved by an inward arm determines the color of that arm.
At a black center the unchanged diagonal is unique. At a white center
the upper corner is unique. -/
theorem inward_color_unique {q t q' t' : Face G} {b w b' w' : Fin n}
    (a : Inward P r q t b w) (a' : Inward P r q' t' b' w') {v}
    (first : v = b ∨ v = w) (second : v = b' ∨ v = w') : c q = c q' := by
  rcases first with rfl|rfl <;> rcases second with h|h
  · subst b'
    have ww : w' = w := by
      by_contra ne
      have low := a.blackLegs w' a'.across ne
      have flat := a'.flat
      omega
    subst w'
    have old := ((a.tips P r q).1.mpr rfl)
    have old' := ((a'.tips P r q').1.mpr rfl)
    by_contra ne
    exact old'.2 (other_corners_shared a.across old.1 old.2 old'.1 (fun e => ne (congrArg c e.symm)))
  · exact False.elim (by have hw := a'.white; rw [←h,a.start.black] at hw; contradiction)
  · exact False.elim (by have hb := a'.start.black; rw [←h,a.white] at hb; contradiction)
  · subst w'
    have same : t = t' := by
      by_contra ne
      have endData := (a.tips P r t).2.mpr rfl
      have bt' := other_corners_shared (G.symmetric _ _ a.across) endData.1 endData.2 a'.target (Ne.symm ne)
      have lo := wedge_corners P r a.start bt'
      have hi := a.rise
      have hi' := a'.rise
      have band := a.band P r
      have band' := a'.band P r
      omega
    exact (a.same_color P r c proper).trans ((congrArg c same).trans (a'.same_color P r c proper).symm)

def UsedColor (color : ZMod 3) (v : Fin n) : Prop :=
  ∃ q t b w, Inward P r q t b w ∧ c q = color ∧ (v = b ∨ v = w)

include proper in
theorem color_exclusive {i j v} (a : UsedColor P r c i v) (b : UsedColor P r c j v) : i = j := by
  obtain ⟨_,_,_,_,a,rfl,av⟩ := a
  obtain ⟨_,_,_,_,b,rfl,bv⟩ := b
  exact inward_color_unique P r c proper a b av bv

include proper in
/-- The repaired strand has an explicit displacement bound. Every changed
center goes down by exactly one and records its arm color. -/
theorem repair_colored {s t} (path : Strand P r s (corner t)) :
    ∃ f, Binary P f ∧ (support P f).card = (support P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner s)/6 → f x = initial P r x) ∧
      (∀ x, f x = initial P r x ∨ (f x = initial P r x - 1 ∧ UsedColor P r c (c s) x)) ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = t then 1 else 0) - (if g = s then 1 else 0) := by
  generalize eq : corner t = dst at path
  induction path with
  | peak z =>
    cases eq
    refine ⟨initial P r,fun e => ?_,rfl,fun _ _ => rfl,fun _ => Or.inl rfl,?_⟩
    · unfold initial; rw [height_load]; split_ifs <;> simp
    · intro g; rw [initial_occ]; ring
  | blackEnd | whiteEnd => cases eq
  | @extend q u b w s a tail ih =>
    obtain ⟨f,bin,size,low,displ,occ⟩ := ih eq
    obtain ⟨newBin,newSize⟩ := a.splice P r f bin low
    have band := a.band P r
    have bw : b ≠ w := fun h => by have z := a.start.black; simp [h,a.white] at z
    refine ⟨inwardPotential f b w,newBin,newSize.trans size,?_,?_,?_⟩
    · intro x hx
      have xb : x ≠ b := fun h => by subst x; omega
      have xw : x ≠ w := fun h => by subst x; omega
      simp [inwardPotential,xb,xw,low x (by omega)]
    · intro x
      by_cases xb : x = b
      · subst x; right
        exact ⟨by simp [inwardPotential,bw,low b (by omega)],q,u,b,w,a,rfl,.inl rfl⟩
      by_cases xw : x = w
      · subst x; right
        exact ⟨by simp [inwardPotential,xb,low w (by omega)],q,u,b,w,a,rfl,.inr rfl⟩
      simpa [inwardPotential,xb,xw,a.same_color P r c proper] using displ x
    · intro g
      rw [a.transfers P r,occ]; ring

#print axioms inward_color_unique
#print axioms repair_colored
end HeZhang.FacialMap.Sphere.Branch222
