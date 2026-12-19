import CapDefects101

namespace CapReturn101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapTrunc101 CapOffset101 CapTransport101 CapCube101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {P : Code → Prop} {q N : ℕ}

def centers (P : Code → Prop) (ν : Code) (D : ℕ) :=
  (square zero D).toFinset.filter (fun z => P (shift z ν))

theorem centers_mem {D : ℕ} {z : Site} :
    z∈centers P ν D ↔ z∈square zero D ∧ P (shift z ν) := by
  simp only [centers,Finset.mem_filter,List.mem_toFinset]

theorem size_at (P : Code → Prop) (ν : Code) (s : Site) (D : ℕ) :
    tally (square zero D) (mass P) (shift s ν)=
      ((square s D).toFinset.filter (fun z => P (shift z ν))).card := by
  rw [tally_at]
  have he : tally (square s D) (mass P) ν =
      ∑ z∈(square s D).toFinset, mass P (shift z ν) :=
    (List.sum_toFinset _ (square_nodup _ _)).symm
  rw [he]
  simp only [mass,Finset.sum_boole,Nat.cast_id]

theorem size (P : Code → Prop) (ν : Code) (D : ℕ) :
    tally (square zero D) (mass P) ν=(centers P ν D).card := by
  have h := size_at P ν zero D
  rw [shift_zero] at h
  exact h

def Returns (P : Code → Prop) (ν : Code) :=
  ∃ q : ℕ, ∃ᶠ n : ℕ in atTop,
    (2^n)*(2^n) ≤ q*(centers P ν (2^n)).card

def thin (P : Code → Prop) (q N : ℕ) (ν : Code) :=
  P ν ∧ ∀ n : ℕ, N ≤ n →
    q*tally (square zero (2^n)) (mass P) ν < (2^n)*(2^n)

theorem thin_meas (hp : Measurable P) (q N : ℕ) :
    Measurable (thin P q N) := by
  apply Measurable.and hp
  apply Measurable.forall
  intro n
  exact (measurable_of_countable (fun t : ℕ => N≤n → q*t<(2^n)*(2^n))).comp
    (tally_meas (square zero (2^n)) (meas_mass hp))

theorem sparse (P : Code → Prop) (ν : Code) (q N : ℕ) :
    q*tally (square zero (2^N)) (mass (thin P q N)) ν ≤
      (square zero (2^N)).length := by
  rw [size,square_card]
  by_cases h : (centers (thin P q N) ν (2^N)).Nonempty
  · obtain ⟨s,hs⟩ := h
    obtain ⟨hs,hp⟩ := centers_mem.mp hs
    have hh := hp.2 (N+1) (by omega)
    rw [pow_succ,size_at] at hh
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans (hh.le.trans ?_)
    · intro z hz
      obtain ⟨hz,hq⟩ := centers_mem.mp hz
      rw [Finset.mem_filter,List.mem_toFinset]
      refine ⟨?_,hq.1⟩
      rw [mem_square] at hs hz ⊢
      dsimp only [zero] at hs hz
      omega
    exact Nat.mul_le_mul (by omega) (by omega)
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem small (hs : Stationary μ) (hp : Measurable P) (q N : ℕ) :
    q*(μ:Measure Code) {ν | thin P q N ν} ≤ 1 := by
  let l := square zero (2^N)
  have h := E_mono (μ:=(μ:Measure Code)) (fun ν => sparse P ν q N)
  have hm := thin_meas hp q N
  have hc : E (μ:Measure Code) (fun _ => l.length) = (l.length:ℝ≥0∞) := by
    simp only [E,lintegral_const,measure_univ,mul_one]
  rw [E_scale,E_tally hs _ (meas_mass hm),E_mass _ hm,hc,mul_left_comm] at h
  have hd : (l.length:ℝ≥0∞)≠0 := by simp [l,square_card]
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).mp
    (by rw [mul_one];exact h)

theorem recurrent (hs : Stationary μ) (hp : Measurable P) :
    ∀ᵐ ν ∂(μ:Measure Code), P ν → Returns P ν := by
  let U := {ν | ¬(P ν → Returns P ν)}
  rw [ae_iff]
  change (μ:Measure Code) U=0
  by_contra hn
  obtain ⟨q,hq⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (by simp : (1:ℝ≥0∞)≠⊤) hn)
  have hg := (ENNReal.div_lt_iff (Or.inl hn) (Or.inr (by simp))).mp hq
  let V := fun N => {ν | thin P q N ν}
  have hv : Monotone V := by
    intro m n h ν hν
    exact ⟨hν.1,fun k hk => hν.2 k (h.trans hk)⟩
  have hu : U ⊆ ⋃ N,V N := by
    intro ν hν
    obtain ⟨h₁,h₂⟩ := Classical.not_imp.mp hν
    obtain ⟨N,hN⟩ := eventually_atTop.1 (not_frequently.1 (_root_.not_exists.mp h₂ q))
    refine Set.mem_iUnion.mpr ⟨N,h₁,?_⟩
    intro n hn
    rw [size]
    exact Nat.lt_of_not_ge (hN n hn)
  apply (not_le.mpr hg)
  apply (mul_le_mul_of_nonneg_left (measure_mono hu) bot_le).trans
  rw [hv.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le (small hs hp q)

theorem family {ι : Type} [Countable ι] (hs : Stationary μ)
    (P : ι → Code → Prop) (hp : ∀ i, Measurable (P i)) :
    ∀ᵐ ν ∂(μ:Measure Code), ∀ i, P i ν → Returns (P i) ν :=
  ae_all_iff.mpr (fun i => recurrent hs (hp i))

open CapCargo101 CapPrune101 CapSpots101 CapSignal101 CapCrossLimit101 CapCanvas101
  CapWide101 CapDefects101
variable {V I : Type}

def Repeated (F : Series V I ℝ) (tests : ℕ → Tests I) (d q : ℕ) :=
  ∀ {ι : Type} [Countable ι] (P : ι → Code → Prop), (∀ i, Measurable (P i)) →
    ∃ ν, Snapshot F tests ν d q ∧ ∀ i, P i ν → Returns (P i) ν

set_option maxHeartbeats 800000 in
theorem repeated (ha : Accumulates ℝ) (F : Series V I ℝ) :
    ∃ d : ℕ, ∀ tests : ℕ → Tests I, ∃ q, Repeated F tests d q := by
  obtain ⟨d,hd,hb⟩ := both_ae ha F
  refine ⟨d,?_⟩
  intro tests
  obtain ⟨μ,hμ⟩ := CapProcess101.from_series F tests
  have hv := fun j => (F.finite j).valid
  have hs := stationary_of hμ hv
  have h₀ := finite_total hμ hs (by decide : 0<3)
  have h₁ := finite_total hμ hs (by decide : 1<3)
  have h₂ := finite_total hμ hs (by decide : 2<3)
  obtain ⟨q,hq,hm,hr⟩ := prune hμ hv
  have hth : ∀ᵐ ν ∂(μ:Measure Code),
      (∃ i : ℕ, Marks q ν (point i)) → Snapshot F tests ν d q := by
    filter_upwards [hμ.2.1,hb hμ,hr,slow_tail hs h₀ h₁ q,
      gap_sparse hs h₂ q,busy_sparse hs h₂,population hs (by decide) h₀,
      population hs (by decide) h₁,population hs (by decide) h₂] with
        ν hw hx hl ht hg hu ht₀ ht₁ ht₂
    intro ho
    exact ⟨hw.1,hx.1,hd,hq,ho,hx.2.1,hx.2.2,hl,
      rare hx.1 (by omega) hx.2.1 ht,hg,hu,ht₀,ht₁,ht₂⟩
  refine ⟨q,?_⟩
  intro ι _ P hp
  obtain ⟨ν,⟨h,hf⟩,h'⟩ := CapPrune101.witness hm (hth.and (family hs P hp))
  exact ⟨ν,h h',hf⟩

end
end CapReturn101

#print axioms CapReturn101.size
#print axioms CapReturn101.sparse
#print axioms CapReturn101.small
#print axioms CapReturn101.recurrent
#print axioms CapReturn101.family
#print axioms CapReturn101.repeated
