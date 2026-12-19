import D2Divisor104

/-! D0 scalar disintegration. A fixed record has exactly its positive
valuation volume divided by twice the shrinkage. -/
namespace Erdos104C4.Bridge
open Erdos104.Sampling.Sweep Erdos104.OrderDet Finset
noncomputable section
open scoped Classical

variable {P K R : Type} [Field K] {S : Finset P} {v : P → LocalOrder K}
    {L : P → Finset Tile} {z : R → K} {T : Finset R} {a : ℝ}

def volumes (S : Finset P) (v : P → LocalOrder K) (T : Finset R) (z : R → K) :=
  (∑ r∈T, positive S v (z r)) / (2 * (T.card:ℝ))

def rate (T : Finset R) (v : P → LocalOrder K) (z : R → K) (a : ℝ) (p : P) (t : ℝ) :=
  (∑ r∈T, slab v (z r) a p t) / (T.card:ℝ)

theorem rate_mem (T : Finset R) (v : P → LocalOrder K) (z : R → K) (a : ℝ) (p : P) (t : ℝ) :
    0 ≤ rate T v z a p t ∧ rate T v z a p t ≤ 1 := by
  by_cases g : T.Nonempty
  · have n : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr g
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => by unfold slab;split <;> norm_num) n.le
    rw [rate,div_le_iff₀ n,one_mul]
    refine le_trans (b:=∑ _∈T, (1:ℝ)) (sum_le_sum fun i _ => ?_) (by simp)
    unfold slab
    split <;> norm_num
  simp [rate,not_nonempty_iff_eq_empty.mp g]

theorem Ledger.same (u : Ledger T z a S v L) (ha : 0<a)
    (nz : ∀ r∈T, z r≠0)
    {p : P} {i : Tile} {t : ℝ} (hp : p∈S) (hi : i∈L p) (f : free i t) :
    rate T v z a p t = rate T v z a p (mid i) := by
  unfold rate
  congr 1
  refine sum_congr rfl fun r hr => ?_
  simp only [slab,u.flat ha (nz r hr) hp hi hr f]

def integralRate (T : Finset R) (v : P → LocalOrder K) (z : R → K) (a : ℝ)
    (S : Finset P) (L : P → Finset Tile) :=
  Erdos104.D6.total (S.sigma L) (fun i => len i.2)
    (fun i => rate T v z a i.1 (mid i.2))

theorem Ledger.exactly (u : Ledger T z a S v L) (ha : 0<a)
    (nz : ∀ r∈T, z r≠0) :
    integralRate T v z a S L * a = volumes S v T z := by
  unfold integralRate Erdos104.D6.total rate volumes
  simp only [←mul_div_assoc,mul_sum]
  rw [←sum_div,sum_comm]
  rw [sum_congr (s₁:=T) rfl (g:=fun r => positive S v (z r)/(2*a))
    (fun r hr => u.integral ha (nz r hr) hr)]
  rw [←sum_div]
  by_cases h : T.Nonempty
  · have n : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr h
    field_simp
  simp [not_nonempty_iff_eq_empty.mp h]

theorem ledger_identity
    (left : Ledger T (fun r => z r-4) 1 S v L)
    (right : Ledger T z a S v L) (ha : 0<a)
    (pr : productBound S v)
    (ok : ∀ r∈T, z r≠0 ∧ z r-4≠0 ∧ outside S v (z r) ∧ outside S v (z r-4)) :
    integralRate T v (fun r => z r-4) 1 S L = volumes S v T z ∧
    integralRate T v z a S L * a = volumes S v T z := by
  have l := left.exactly zero_lt_one (fun r hr => (ok r hr).2.1)
  rw [mul_one] at l
  refine ⟨l.trans ?_, right.exactly ha (fun r hr => (ok r hr).1)⟩
  unfold volumes
  congr 1
  apply sum_congr rfl
  intro r hr
  obtain ⟨h,d,o,e⟩ := ok r hr
  exact translate pr h d o e

theorem volumes_le {B : ℝ} (pos : 0≤B)
    (h : ∀ r∈T, positive S v (z r) ≤ 4*B) :
    volumes S v T z ≤ 2*B := by
  by_cases g : T.Nonempty
  · have n : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr g
    rw [volumes,div_le_iff₀ (by positivity)]
    exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul];ring)
  rw [not_nonempty_iff_eq_empty.mp g]
  simpa [volumes] using mul_nonneg (by norm_num : (0:ℝ)≤2) pos

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.ledger_identity
