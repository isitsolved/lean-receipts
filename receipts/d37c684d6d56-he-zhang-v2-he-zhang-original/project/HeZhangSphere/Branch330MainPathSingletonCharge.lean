import HeZhangSphere.Branch330MainPathSingletonPort

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {P : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

/-- The only gain when one A face is kept at the cutoff is the unit
from an upper C hexagon whose lower A face is that A face and whose
lower B face is at the cutoff height. -/
theorem CStarFrame.singleton_charge_change {g a : Face G} (F : CStarFrame P r g A B)
    (H : CStarHeights F) (part : (A ++ B ++ C).Perm G.faces)
    (gC : g.val ∈ C) (aA : a.val ∈ A) {h : ℕ}
    (aLev : height P r (corner a) = 6*h)
    {s : Face G → Bool}
    (cut : ∀ f, s f = true ↔ 6*h < height P r (corner f) ∨ f = a) :
    faceHighCharge P s g.val -
      faceHighCharge P (fun f => decide (6*h < height P r (corner f))) g.val =
      if height P r (corner g) = 6*(h+1) ∧ F.aDrop.other = a ∧
          height P r (corner F.bDrop.other) = 6*h then 1 else 0 := by
  classical
  let s₀ : Face G → Bool := fun f => decide (6*h < height P r (corner f))
  have above₀ (f : Face G) (hf : 6*h < height P r (corner f)) : s₀ f = true := by
    simp [s₀,hf]
  have below₀ (f : Face G) (hf : height P r (corner f) < 6*h) : s₀ f = false := by
    simp [s₀,show ¬ 6*h < height P r (corner f) by omega]
  have above (f : Face G) (hf : 6*h < height P r (corner f)) : s f = true :=
    (cut f).mpr (.inl hf)
  have below (f : Face G) (hf : height P r (corner f) < 6*h) : s f = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    rcases (cut f).mp t with hi|eq
    · omega
    · rw [eq,aLev] at hf
      omega
  have same {f : Face G} (fa : f ≠ a) : s f = s₀ f := by
    cases e : s f <;> cases d : s₀ f <;> first
    | rfl
    | have lt : 6*h < height P r (corner f) := by simpa [s₀] using d
      simp [above f lt] at e
    | have lt : 6*h < height P r (corner f) := ((cut f).mp e).resolve_right fa
      simp [above₀ f lt] at d
  change faceHighCharge P s g.val - faceHighCharge P s₀ g.val = _
  rw [F.charge_cases H part s h above below,F.charge_cases H part s₀ h above₀ below₀]
  by_cases sameHeight : height P r (corner g) = 6*h
  · have gNe : g ≠ a := fun eq => (main_C_not_AB part gC).1 (eq.symm ▸ aA)
    have sg₀ : s₀ g = false := by simp [s₀,sameHeight]
    have sg := (same gNe).trans sg₀
    have upper : height P r (corner g) ≠ 6*(h+1) := by omega
    simp [sameHeight,upper,shoreMark,sg,sg₀]
  by_cases upper : height P r (corner g) = 6*(h+1)
  · have aLow : height P r (corner F.aDrop.other) = 6*h := by have := H.aDrop; omega
    have a₀ : s₀ F.aDrop.other = false := by simp [s₀,aLow]
    have bNe : F.bDrop.other ≠ a := fun eq => main_A_not_B part aA (eq ▸ F.bDropB)
    have bEq := same bNe
    have aEq : s F.aDrop.other = decide (F.aDrop.other = a) := by
      cases e : s F.aDrop.other <;> by_cases h : F.aDrop.other = a
      · have := (cut _).mpr (.inr h)
        simp [e] at this
      · simp [h]
      · simp [h]
      · have := ((cut _).mp e).resolve_right h
        omega
    by_cases bLow : height P r (corner F.bDrop.other) = 6*h
    · have b₀ : s₀ F.bDrop.other = false := by simp [s₀,bLow]
      simp [sameHeight,upper,shoreMark,aEq,a₀,bEq,b₀,bLow]
    · have bh := H.bDrop.resolve_right (fun eq => bLow (by omega))
      have b₀ : s₀ F.bDrop.other = true := above₀ _ (by omega)
      simp [sameHeight,upper,shoreMark,aEq,a₀,bEq,b₀,bLow]
  · simp [sameHeight,upper]

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.singleton_charge_change
