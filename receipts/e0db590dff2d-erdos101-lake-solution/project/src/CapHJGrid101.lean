import CapHJDense101
import Mathlib.Data.ZMod.Basic

noncomputable section
open Classical Combinatorics CapHJ101
namespace CapHJGrid101
variable {A I X G : Type}
set_option maxHeartbeats 650000

section
variable [AddCommGroup G] [Fintype I]

def offset (φ : A → G) (w : I → A) := ∑ i, φ (w i)

def stepCount (l : Line A I) := (Finset.univ.filter (fun i => l.idxFun i = none)).card

def combBase (φ : A → G) (l : Line A I) : G :=
  ∑ i, (l.idxFun i).elim 0 φ

theorem step_bounds (l : Line A I) : 0 < stepCount l ∧ stepCount l ≤ Fintype.card I := by
  obtain ⟨i, hi⟩ := l.proper
  exact ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
    Finset.card_le_univ _⟩

theorem offset_line (φ : A → G) (l : Line A I) (a : A) :
    offset φ (l a) = combBase φ l + stepCount l • φ a := by
  unfold offset combBase stepCount
  rw [← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : l.idxFun i <;> simp [h]

def model (φ : A → G) (P : G → Prop) (k : ℕ) (g : G) :=
  ∀ a, P (g + k • φ a)

theorem shift_dens [Fintype G] (P : G → Prop) (b : G) :
    dens (fun g => P (g+b)) = dens P :=
  (av_equiv (Equiv.addRight b) (fun g => bit (P g))).symm

theorem shift_line [Fintype G] (P : G → Prop) (φ : A → G) (l : Line A I) :
    dens (fun g => ∀ a, P (g + offset φ (l a))) = dens (model φ P (stepCount l)) := by
  rw [← shift_dens (model φ P (stepCount l)) (combBase φ l)]
  simp only [model, offset_line, add_assoc]

end

theorem scale [Fintype X] [Nonempty X] (P : X → Prop) (c : ℕ) [DecidablePred P]
    (hc : 0 < c) :
    (1 / (c:ℝ) ≤ dens P) ↔ Fintype.card X ≤ c * (Finset.univ.filter P).card := by
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  have hcr : 0 < (c : ℝ) := by positivity
  rw [dens_count, ← div_eq_mul_inv, div_le_div_iff₀ hcr hx, one_mul, mul_comm _ (c:ℝ)]
  norm_cast

theorem frequent (A : Type) [Fintype A] [Nonempty A] (c : ℕ) (hc : 0 < c) :
    ∃ m B : ℕ, 0 < B ∧ ∀ G : Type, ∀ _ : AddCommGroup G, ∀ _ : Fintype G, ∀ φ : A → G,
      ∀ P : G → Prop, 1 / (c : ℝ) ≤ dens P →
        ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ 1 / (B : ℝ) ≤ dens (model φ P k) := by
  let δ : ℝ := 1 / c
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 : δ ≤ 1 := (div_le_one (by positivity : 0 < (c : ℝ))).mpr (by exact_mod_cast hc)
  obtain ⟨I, fi, hi⟩ := densityHJ A (δ / 2) (half_pos hδ)
  have htrue : δ / 2 ≤ dens (fun _ : I → A => True) := by
    simp only [dens, bit, ↓reduceIte, av_const]
    linarith
  let _ : Nonempty (Line A I) := ⟨(hi _ htrue).choose⟩
  refine ⟨Fintype.card I, c * 2 * Fintype.card (Line A I), by positivity,
    fun G _ _ φ P hp => ?_⟩
  obtain ⟨l,hl⟩ := lines_in_many (Y:=G) (fun w g => P (g + offset φ w)) hδ hi
    (av_lower (fun w => by rw [shift_dens]; exact hp))
  rw [shift_line] at hl
  refine ⟨stepCount l, (step_bounds l).1, (step_bounds l).2, ?_⟩
  unfold δ at hl
  simpa only [Nat.cast_mul, Nat.cast_ofNat, div_div_eq_mul_div, div_div] using hl

abbrev Torus (N : ℕ) := ZMod N × ZMod N

def advance {N : ℕ} (z : ZMod N) (k i : ℕ) : ZMod N := z + ↑(2 * k * i)

def anchor (t : ℕ) {N : ℕ} (P : Torus N → Prop) (k : ℕ) (g : Torus N) :=
  ∀ i j : Fin t, P (advance g.1 k i.val, advance g.2 k j.val)

/-- Many translates, **one** common step; no prime or divisibility condition on the torus. -/
theorem abundance (t c : ℕ) [NeZero t] (hc : 0 < c) :
    ∃ m B : ℕ, 0 < B ∧ ∀ N : ℕ, ∀ _ : NeZero N, ∀ P : Torus N → Prop,
      ∀ _ : DecidablePred P, N^2 ≤ c * (Finset.univ.filter P).card →
        ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ∃ A : Finset (Torus N), N^2 ≤ B * A.card ∧
          ∀ g ∈ A, anchor t P k g := by
  obtain ⟨m,B,hB,hm⟩ := frequent (Fin t × Fin t) c hc
  refine ⟨m,B,hB,fun N _ P _ hp => ?_⟩
  have hc' : Fintype.card (Torus N) = N^2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [← hc', ← scale P c hc] at hp
  let φ := fun p : Fin t × Fin t => ((↑(2 * p.1.val), ↑(2 * p.2.val)) : Torus N)
  obtain ⟨k,hk,hk',h⟩ := hm (Torus N) inferInstance inferInstance φ P hp
  rw [scale _ B hB, hc'] at h
  refine ⟨k,hk,hk',_,h,fun g hg i j => ?_⟩
  have hi := (Finset.mem_filter.mp hg).2 (i,j)
  have he : g + k • φ (i,j) = (advance g.1 k i.val, advance g.2 k j.val) := by
    apply Prod.ext
    · change g.1 + k • ((↑(2 * i.val)) : ZMod N) = advance g.1 k i.val
      simp only [advance, nsmul_eq_mul, Nat.cast_mul]
      ring
    · change g.2 + k • ((↑(2 * j.val)) : ZMod N) = advance g.2 k j.val
      simp only [advance, nsmul_eq_mul, Nat.cast_mul]
      ring
  rwa [he] at hi

end CapHJGrid101

