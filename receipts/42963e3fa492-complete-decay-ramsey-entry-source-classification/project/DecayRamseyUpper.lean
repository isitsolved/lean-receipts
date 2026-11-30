import DecayForcing
import Mathlib.Combinatorics.Pigeonhole

namespace DecayClassification

/-- Extract t vertices whose outgoing edges to later selected vertices
depend only on the earlier vertex. -/
theorem extract_vertices {n : ℕ} (c : Fin n × Fin n → ℕ) (r : ℕ) (hr : 2 ≤ r) :
    ∀ t (s : Finset (Fin n)), r^t ≤ s.card →
      (∀ x ∈ s, ∀ y ∈ s, x < y → c (x,y) < r) →
      ∃ H ⊆ s, H.card = t ∧ ∃ label : Fin n → ℕ,
        (∀ x ∈ H, label x < r) ∧ ∀ x ∈ H, ∀ y ∈ H, x < y → c (x,y) = label x := by
  classical
  intro t
  induction t with
  | zero =>
    intro s _ _
    exact ⟨∅,Finset.empty_subset _,rfl,fun _ => 0,by simp,by simp⟩
  | succ t ih =>
    intro s size colored
    have hpow : 0 < r^t := pow_pos (by omega) _
    have hn : s.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by omega) _) size)
    let u := s.min' hn
    have hu : u ∈ s := s.min'_mem hn
    let R := s.erase u
    have above (v : Fin n) (hv : v ∈ R) : u < v :=
      lt_of_le_of_ne (s.min'_le v (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv).symm
    have enough : (Finset.range r).card * (r^t-1) < R.card := by
      dsimp [R]; rw [Finset.card_erase_of_mem hu,Finset.card_range, Nat.mul_sub, Nat.mul_one]
      rw [pow_succ,mul_comm] at size
      have enough : r ≤ r*r^t := by nlinarith [Nat.mul_le_mul_left r (show 1 ≤ r^t by omega)]
      omega
    obtain ⟨p,hp,hpcount⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun v => c (u,v)) (s := R) (t := Finset.range r)
      (fun v hv => Finset.mem_range.mpr (colored _ hu _ (Finset.mem_of_mem_erase hv) (above v hv))) enough
    let T := R.filter fun v => c (u,v) = p
    have count : r^t ≤ T.card := by dsimp [T]; omega
    have sub (x : Fin n) (hx : x ∈ T) : x ∈ s := Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
    obtain ⟨H,hHT,hsize,f,hf,hedge⟩ :=
      ih T count (fun x hx y hy => colored x (sub x hx) y (sub y hy))
    have huH : u ∉ H := fun h => (lt_irrefl u) (above u (Finset.mem_filter.mp (hHT h)).1)
    refine ⟨insert u H,Finset.insert_subset hu (fun x hx => sub x (hHT hx)),
      by rw [Finset.card_insert_of_notMem huH,hsize], Function.update f u p, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with eq | hx
      · subst x; simpa using Finset.mem_range.mp hp
      · rw [Function.update_of_ne (by intro eq; exact huH (eq ▸ hx) : x ≠ u)]
        exact hf x hx
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with eq | hx
      · subst x
        have hyH := (Finset.mem_insert.mp hy).resolve_left hxy.ne'
        simpa using (Finset.mem_filter.mp (hHT hyH)).2
      · have yne : y ≠ u := by
          have := above x (Finset.mem_filter.mp (hHT hx)).1
          exact (this.trans hxy).ne'
        have hyH := (Finset.mem_insert.mp hy).resolve_left yne
        rw [Function.update_of_ne (by intro eq; exact huH (eq ▸ hx) : x ≠ u)]
        exact hedge _ hx _ hyH hxy

theorem ramsey_supplier : RamseySupplier := by
  intro r k hr hk
  have hM : 2 ≤ r^(r*k) := by
    have := pow_le_pow_right₀ (by omega : 1 ≤ r) (show 1 ≤ r*k by nlinarith)
    simpa using hr.trans (by simpa using this)
  refine ⟨r^(r*k),hM,le_rfl,?_⟩
  intro n c s hs colored
  obtain ⟨H,_,hc,f,hf,hedge⟩ := extract_vertices c r hr (r*k) s hs.ge colored
  obtain ⟨i,_,hcount⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (s := H) (t := Finset.range r)
    (fun x hx => Finset.mem_range.mpr (hf x hx))
    (Finset.nonempty_range_iff.mpr (by omega)) (by simpa using hc.ge : (Finset.range r).card*k ≤ H.card)
  obtain ⟨K,sub,hK⟩ := Finset.exists_subset_card_eq hcount
  refine ⟨K,hK,i,?_⟩
  intro x hx y hy hxy
  exact (hedge x (Finset.mem_filter.mp (sub hx)).1 y (Finset.mem_filter.mp (sub hy)).1 hxy).trans
    (Finset.mem_filter.mp (sub hx)).2

/-- Unconditional forcing direction of the classification, with finite integer
color counts and the paper's strict tail condition. -/
theorem tail_implies_decay_ramsey (a : ℕ → ℝ) : TailTest a → DecayRamsey a :=
  forcing_of_tail ramsey_supplier a

#print axioms tail_implies_decay_ramsey

end DecayClassification
