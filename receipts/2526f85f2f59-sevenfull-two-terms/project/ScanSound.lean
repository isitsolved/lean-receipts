import CutBills
import ScanCertificates

/-! Soundness of the finite search, proved against the actual graph. -/
namespace Prizmic.Small

theorem allUp_elim {f : ℕ → Bool} {n k : ℕ} (h : allUp f n = true) (hk : k ≤ n) :
    f k = true := by
  induction n with
  | zero => rw [show k=0 by omega]; exact h
  | succ n ih =>
    rw [allUp,Bool.and_eq_true] at h
    rcases hk.eq_or_lt with he|he
    · rw [he]; exact h.1
    · exact ih h.2 (by omega)

namespace Instance
variable (G : Instance)

theorem bound_ok (d : ℕ) :
    bound G.s.n (G.num (d+1)) (G.vol (d+1)) d (G.mult d) (G.cut d) ≤ G.cut (d+1) := by
  unfold bound
  apply max_le
  · split
    · omega
    · next h => exact G.cut_pos (d+1) (by omega) (by omega)
  · exact max_le (G.cut_class d) (G.cut_capacity (d+1))

theorem advance {fuel d : ℕ} {ok alt : Bool} (hd : d ≤ G.s.n)
    (h : scan G.s (fuel+1) d (G.num d) (G.vol d) (G.cut d)
      (G.s.cap-G.spent d) ok alt = true) :
    scan G.s fuel (d+1) (G.num (d+1)) (G.vol (d+1)) (G.cut (d+1))
      (G.s.cap-G.spent (d+1)) (ok && regular G.s d (G.mult d))
      (alt && fits G.s d (G.mult d) (G.cut (d+1))) = true := by
  obtain ⟨hm,ht⟩ := G.split_data d
  have h₁ : G.num d-G.mult d=G.num (d+1) := by omega
  have h₂ : G.vol d-d*G.mult d=G.vol (d+1) := by omega
  have h₃ : G.price d * G.cut (d+1) ≤ G.s.cap-G.spent d := by
    have hh := G.spent_bound (d+1)
    rw [spent] at hh
    omega
  have hb := G.bound_ok d
  rw [scan] at h
  have h₄ := allUp_elim h (show G.mult d ≤ G.num d by omega)
  dsimp only at h₄
  rw [h₁,h₂,if_pos ⟨show d*G.mult d ≤ G.vol d by omega,G.mean_bound (d+1),
    (Nat.mul_le_mul_left (G.price d) hb).trans h₃⟩] at h₄
  have h₅ : G.cut (d+1) ≤
      (if G.mult d=0 then G.cut d else (G.s.cap-G.spent d)/G.price d) := by
    split
    · next he => rw [G.cut_missing d he]
    · have hc : 0 < G.price d := fee_pos _ G.rpos (hd.trans G.nbound)
      exact (Nat.le_div_iff_mul_le hc).mpr (by rwa [Nat.mul_comm])
  have h₆ := allUp_elim h₄ h₅
  rw [if_pos ⟨hb,or_iff_not_imp_left.mpr (fun hn => G.cut_missing d (by omega)),
    G.cut_parity (d+1),or_iff_not_imp_left.mpr (fun hn => G.cut_empty (d+1) (by omega)),
    h₃⟩] at h₆
  rw [spent,← Nat.sub_sub]
  exact h₆

theorem track {fuel d : ℕ} {ok alt : Bool} (hspan : d+fuel = G.s.n+1)
    (h : scan G.s fuel d (G.num d) (G.vol d) (G.cut d)
      (G.s.cap-G.spent d) ok alt = true) :
    (ok = true ∧ ∀ i, d ≤ i → i ≤ G.s.n → regular G.s i (G.mult i) = true) ∨
    (alt = true ∧ ∀ i, d ≤ i → i ≤ G.s.n →
      fits G.s i (G.mult i) (G.cut (i+1)) = true) := by
  induction fuel generalizing d ok alt with
  | zero =>
    rw [scan,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .inl ⟨h,fun i hi hj => by omega⟩
    · exact .inr ⟨h,fun i hi hj => by omega⟩
  | succ fuel ih =>
    have ha := G.advance (by omega) h
    rcases ih (by omega) ha with ⟨hf,hg⟩|⟨hf,hg⟩
    · rw [Bool.and_eq_true] at hf
      obtain ⟨hx,hy⟩ := hf
      left
      refine ⟨hx,?_⟩
      intro i hi hj
      rcases hi.eq_or_lt with he|he
      · rwa [← he]
      · exact hg i (by omega) hj
    · rw [Bool.and_eq_true] at hf
      obtain ⟨hx,hy⟩ := hf
      right
      refine ⟨hx,?_⟩
      intro i hi hj
      rcases hi.eq_or_lt with he|he
      · rwa [← he]
      · exact hg i (by omega) hj

theorem alternatives (ht : G.s ∈ table) :
    TwoClass G.s.n G.s.R G.E ∨
    (G.s.M ≠ 0 ∧ ∀ i, 1 ≤ i → i ≤ G.s.n →
       (G.mult i,G.cut (i+1)) = G.s.expected i) := by
  have h₁ : G.spent 1 = 0 := by simp [spent,G.initial.2.2]
  have h₂ : scan G.s G.s.n 1 (G.num 1) (G.vol 1) (G.cut 1)
      (G.s.cap-G.spent 1) true (G.s.M != 0) = true := by
    rw [G.initial.1,G.initial.2.1,G.initial.2.2,h₁,Nat.sub_zero]
    exact certified ht
  rcases G.track (by omega) h₂ with ⟨_,h⟩|⟨hn,h⟩
  · left
    intro v hv
    have h₃ := h _ (G.degree_pos hv) (G.degree_le v)
    simp only [regular,Bool.or_eq_true,beq_iff_eq] at h₃
    have := G.mult_pos hv
    omega
  · right
    refine ⟨by simpa using hn,?_⟩
    intro i hi hj
    specialize h i hi hj
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
    exact Prod.ext h.1.symm h.2.symm

end Instance
end Prizmic.Small
#print axioms Prizmic.Small.Instance.alternatives

