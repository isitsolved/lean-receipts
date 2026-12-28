import PermBand
namespace Blockwise
noncomputable section
set_option maxHeartbeats 1700000
variable {n j k : ℕ}

def EndAt (i : Fin j) := i.val = 0 ∨ i.val+1 = j
theorem no_corner {σ : P j} (hj : 4 ≤ j) (hs : Simple σ) (i : Fin j)
    (hi : EndAt i) (hv : EndAt (σ i)) : False := by
  let a := if i.val = 0 then 1 else 0
  let b := if (σ i).val = 0 then 1 else 0
  have band' : band σ a b (j-1) := by
    intro x
    have ht : x.val = i.val ↔ (σ x).val = (σ i).val := by
      rw [←Fin.ext_iff,←Fin.ext_iff,σ.injective.eq_iff]
    unfold a b
    unfold EndAt at *
    split_ifs <;> omega
  have := simple_band hs (show a+(j-1) ≤ j by unfold a; split <;> omega)
    (show b+(j-1) ≤ j by unfold b; split <;> omega) band'
  omega

variable (size : n+1=j+k) (hk : 0 < k)
include size hk
theorem full_end (i : Fin j) {s l : ℕ} (he : s+l ≤ n) (hl : 2 ≤ l) (hp : l < n)
    (h : pin i.val k s = 0) (h' : pin i.val k (s+l-1)+1=j) : EndAt i := by
  unfold EndAt
  unfold pin at h h'
  split_ifs at * <;> omega

theorem project_band {π : P n} {σ : P j} (i : Fin j)
    (hc : ∀ x, σ (collapse size hk i x) = collapse size hk (σ i) (π x))
    {s t l : ℕ} (hl : 2 ≤ l) (hs : s+l ≤ n) (ht : t+l ≤ n) (hb : band π s t l)
    (hj : 4 ≤ j) (hσ : Simple σ) (hproper : l < n) :
    i.val ≤ s ∧ s+l ≤ i.val+k ∧ (σ i).val ≤ t ∧ t+l ≤ (σ i).val+k := by
  let a := pin i.val k s
  let b := pin (σ i).val k t
  let u := pin i.val k (s+l-1)
  let v := pin (σ i).val k (t+l-1)
  have hau : a ≤ u := pin_mono _ _ (by omega)
  have hbv : b ≤ v := pin_mono _ _ (by omega)
  have hu : u < j := (collapse size hk i ⟨s+l-1,by omega⟩).isLt
  have hv : v < j := (collapse size hk (σ i) ⟨t+l-1,by omega⟩).isLt
  have hh (y : Fin j) : a ≤ y.val ∧ y.val ≤ u ↔ b ≤ (σ y).val ∧ (σ y).val ≤ v := by
    dsimp only [a,b,u,v]
    rw [pin_range size hk i _ _ (by omega) (by omega),
        pin_range size hk (σ i) _ _ (by omega) (by omega)]
    constructor
    · rintro ⟨x,hx,hy,rfl⟩
      have h₀ := (hb x).mp ⟨hx,by omega⟩
      exact ⟨π x,h₀.1,by omega,(hc x).symm⟩
    · rintro ⟨z,hx,hy,he⟩
      obtain ⟨x,rfl⟩ := π.surjective z
      have h₀ := (hb x).mpr ⟨hx,by omega⟩
      exact ⟨x,h₀.1,by omega,σ.injective ((hc x).trans he)⟩
  have h₁ (y : Fin j) : a ≤ y.val ∧ y.val < a+(u+1-a) ↔
      b ≤ (σ y).val ∧ (σ y).val < b+(v+1-b) := by have := hh y; omega
  have equal := band_len (show a+(u+1-a) ≤ j by omega) (show b+(v+1-b) ≤ j by omega) h₁
  rw [←equal] at h₁
  rcases simple_band hσ (show a+(u+1-a) ≤ j by omega) (show b+(u+1-a) ≤ j by omega) h₁ with h|h
  · have he : pin i.val k s = pin i.val k (s+l-1) := show a = u by omega
    have he' : pin (σ i).val k t = pin (σ i).val k (t+l-1) := show b = v by omega
    have hsub (i : Fin j) (s : ℕ) (h : pin i.val k s = pin i.val k (s+l-1)) :
        i.val ≤ s ∧ s+l ≤ i.val+k := by
      unfold pin at h
      split_ifs at h <;> omega
    exact ⟨(hsub i s he).1,(hsub i s he).2,hsub _ _ he'⟩
  · exact (no_corner hj hσ i
      (full_end size hk i hs hl hproper (show a=0 by omega) (show u+1=j by omega))
      (full_end size hk (σ i) ht hl hproper (show b=0 by omega) (show v+1=j by omega))).elim

end
end Blockwise

