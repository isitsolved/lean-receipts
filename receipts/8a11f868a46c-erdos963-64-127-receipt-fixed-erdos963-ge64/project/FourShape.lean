import TripleLarge
import ThreeResult
open Finset
namespace H17Proof

def FourOcc (r : Fin 3 → ℤ) : Finset ℤ := insert 1 (univ.image r)

lemma fourAtAnchor {A : Finset ℕ} {u : ℤ} {y z : ℤ}
    (lo : 5 ≤ y) (gap : y+6 ≤ z) (hi : z ≤ 63)
    (h1 : 5 ≤ (bucket A u 1).card)
    (hy : 0 < (bucket A u y).card) (hz : 0 < (bucket A u z).card) : Goal A := by
  have ey : (y.toNat : ℤ) = y := by omega
  have ez : (z.toNat : ℤ) = z := by omega
  apply fourOK_sound 1 y.toNat z.toNat (by rw [ey,ez]; exact distant _ _ lo gap hi) A u
  intro i
  fin_cases i
  · exact h1
  · change 3 < (bucket A u 1).card
    omega
  · change 2 < (bucket A u 1).card
    omega
  · change 0 < (bucket A u 1).card
    omega
  · change 0 < (bucket A u (y.toNat : ℤ)).card
    rwa [ey]
  · change 0 < (bucket A u (z.toNat : ℤ)).card
    rwa [ez]

/-- The two families needing additional checks with exactly four occupied
classes and maximum class normalized to 1. -/
def hardFour (a b c : ℤ) : Prop :=
  (a = 3 ∧ (c = b+2 ∨ c = b+4)) ∨ (5 ≤ a ∧ b = a+2 ∧ c = a+4)

theorem fourSupport_shape {A : Finset ℕ} {u : ℤ} (h : Constraints A u)
    (size : (support A u).card = 4) :
    Goal A ∨ ∃ a b c : ℤ, 3 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 63 ∧
      a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧
      support A u = {1,a,b,c} ∧ hardFour a b c := by
  let D := (support A u).erase 1
  have hD : D.card = 3 := by
    dsimp [D]
    rw [card_erase_of_mem h.anchor,size]
  have dn : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hmin⟩ := exists_min_image D id dn
  let E := D.erase a
  have hE : E.card = 2 := by dsimp [E]; rw [card_erase_of_mem ha,hD]
  obtain ⟨b,c,ne,hpair⟩ := card_eq_two.mp hE
  have arr (x y : ℤ) (xy : x < y) (eq : E = {x,y}) :
      Goal A ∨ ∃ a b c : ℤ, 3 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 63 ∧
      a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧
      support A u = {1,a,b,c} ∧ hardFour a b c := by
    have eD : D = {a,x,y} := by rw [← insert_erase ha]; change insert a E = _; rw [eq]
    have eS : support A u = {1,a,x,y} := by
      rw [← insert_erase h.anchor]
      change insert 1 D = _
      rw [eD]
    have ex : x ∈ E := by simp [eq]
    have ey : y ∈ E := by simp [eq]
    have sx : x ∈ support A u := (mem_erase.mp (mem_erase.mp ex).2).2
    have sy : y ∈ support A u := (mem_erase.mp (mem_erase.mp ey).2).2
    have sa : a ∈ support A u := (mem_erase.mp ha).2
    have ax : a < x := lt_of_le_of_ne (hmin x (mem_erase.mp ex).2)
      (Ne.symm (mem_erase.mp ex).1)
    obtain ⟨la,ua,oa⟩ := h.rangeH a sa
    obtain ⟨lx,ux,ox⟩ := h.rangeH x sx
    obtain ⟨ly,uy,oy⟩ := h.rangeH y sy
    have ne1 : a ≠ 1 := (mem_erase.mp ha).1
    have big : 5 ≤ (bucket A u 1).card := by
      have bound : (∑ i ∈ support A u, (bucket A u i).card) ≤
          ∑ _i ∈ support A u, (bucket A u 1).card :=
        sum_le_sum (fun i hi => (h.maxAtOne i hi).2)
      rw [h.count,sum_const,Nat.nsmul_eq_mul,size] at bound
      omega
    by_cases near : hardFour a x y
    · exact Or.inr ⟨a,x,y,by omega,ax,xy,uy,oa,ox,oy,eS,near⟩
    left
    by_cases small : a = 3
    · exact fourAtAnchor (by omega) (by unfold hardFour at near; omega) uy big
        (h.maxAtOne x sx).1 (h.maxAtOne y sy).1
    · exact fourAtAnchor (by omega) (by unfold hardFour at near; omega) uy big
        (h.maxAtOne a sa).1 (h.maxAtOne y sy).1
  rcases lt_or_gt_of_ne ne with hbc|hcb
  · exact arr b c hbc hpair
  · exact arr c b hcb (by simpa [pair_comm] using hpair)

#print axioms fourSupport_shape
end H17Proof
