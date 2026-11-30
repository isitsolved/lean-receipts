import DecayClassification

namespace DecayClassification

/-- Every M-set contains a late edge. Count the pairs consisting of an M-set
and a late edge it contains. -/
theorem finite_density {n M : ℕ} (hM : 2 ≤ M) (hn : M ≤ n)
    (late : Finset (Fin n × Fin n)) (ordered : late ⊆ edges n)
    (hit : ∀ s : Finset (Fin n), s.card = M → ∃ e ∈ late, e.1 ∈ s ∧ e.2 ∈ s) :
    n.choose 2 ≤ late.card * M.choose 2 := by
  classical
  let sets := (Finset.univ : Finset (Fin n)).powersetCard M
  let family (e : Fin n × Fin n) := sets.filter fun s => e.1 ∈ s ∧ e.2 ∈ s
  have cover : sets ⊆ late.biUnion family := by
    intro s hs
    obtain ⟨e,he,hes⟩ := hit s (Finset.mem_powersetCard.mp hs).2
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨hs,hes⟩⟩
  have counts : ∀ e ∈ late, (family e).card ≤ (n-2).choose (M-2) := by
    intro e he
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp (ordered he)).2
    let pair : Finset (Fin n) := {e.1,e.2}
    have cp : pair.card = 2 := by simp [pair,hlt.ne]
    let residual := (Finset.univ \ pair).powersetCard (M-2)
    have maps {s} (hs : s ∈ family e) : pair ⊆ s := by
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hs
      intro x h
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    have bound : (family e).card ≤ residual.card := by
      apply Finset.card_le_card_of_injOn (fun s => s \ pair)
      · intro s hs
        change s ∈ (Finset.univ.powersetCard M).filter (fun u => e.1 ∈ u ∧ e.2 ∈ u) at hs
        change s \ pair ∈ (Finset.univ \ pair).powersetCard (M-2)
        apply Finset.mem_powersetCard.mpr
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (by rfl),?_⟩
        rw [Finset.card_sdiff_of_subset (maps hs),cp]
        exact congrArg (· - 2) (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
      · intro s hs t ht eq
        have h := congrArg (fun a : Finset (Fin n) => a ∪ pair) eq
        simpa only [Finset.sdiff_union_of_subset (maps hs), Finset.sdiff_union_of_subset (maps ht)] using h
    simpa [residual,Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ pair),cp] using bound
  have hcount : n.choose M ≤ late.card * (n-2).choose (M-2) := by
    calc
      _ = sets.card := by simp [sets]
      _ ≤ (late.biUnion family).card := Finset.card_le_card cover
      _ ≤ ∑ e ∈ late, (family e).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ late, (n-2).choose (M-2) := Finset.sum_le_sum counts
      _ = _ := by simp
  have times := Nat.mul_le_mul_right (M.choose 2) hcount
  rw [Nat.choose_mul hM] at times
  have pos := Nat.choose_pos (show M-2 ≤ n-2 by omega)
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using times) pos

theorem edge_count_le (n : ℕ) : (edges n).card ≤ n.choose 2 := by
  classical
  let dst := (Finset.univ : Finset (Fin n)).powersetCard 2
  have maps : (edges n).card ≤ dst.card := by
    apply Finset.card_le_card_of_injOn (fun x => ({x.1,x.2} : Finset (Fin n)))
    · intro e he
      have lt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      change ({e.1,e.2} : Finset (Fin n)) ∈ Finset.univ.powersetCard 2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [lt.ne]⟩
    · intro a ha b hb h
      have la : a.1 < a.2 := (Finset.mem_filter.mp ha).2
      have lb : b.1 < b.2 := (Finset.mem_filter.mp hb).2
      change ({a.1,a.2} : Finset (Fin n)) = {b.1,b.2} at h
      have ma : a.1 ∈ ({b.1,b.2} : Finset (Fin n)) := by rw [← h]; simp
      have mb : a.2 ∈ ({b.1,b.2} : Finset (Fin n))  := by rw [← h]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at ma mb
      exact Prod.ext (by rcases ma with h | h <;> rcases mb with h' | h' <;> omega)
        (by rcases ma with h | h <;> rcases mb with h' | h' <;> omega)
  simpa [dst] using maps

theorem late_budget {n : ℕ} (a : ℕ → ℝ) (c : Fin n × Fin n → ℕ) (r : ℕ) (u : ℝ)
    (hb : Bounded a c) (hu : ∀ l, ∑ i ∈ Finset.Ico r l, a i ≤ u) :
    (((edges n).filter (fun e => r ≤ c e)).card : ℝ) ≤ u*(edges n).card := by
  let E := edges n
  let l := E.sup c + 1
  let T := Finset.Ico r l
  have heq : E.filter (fun e => c e ∈ T) = E.filter (fun e => r ≤ c e) := by
    ext e
    simp only [Finset.mem_filter, T, Finset.mem_Ico]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · intro h
      exact ⟨h.1,h.2,Nat.lt_succ_of_le (Finset.le_sup h.1)⟩
  have hc := Finset.sum_card_fiberwise_eq_card_filter E T c
  rw [heq] at hc
  change ((E.filter (fun e => r ≤ c e)).card : ℝ) ≤ u*E.card
  rw [← hc,Nat.cast_sum]
  apply (Finset.sum_le_sum (fun i (_ : i ∈ T) => hb i)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hu l) (by positivity)

/-- A finite Ramsey bound supplies a front-color clique on any M-set if no
edge of that set uses the tail palette. -/
def RamseySupplier : Prop :=
  ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ∃ M : ℕ, 2 ≤ M ∧ M ≤ r^(r*k) ∧
    ∀ n (c : Fin n × Fin n → ℕ) (s : Finset (Fin n)), s.card = M →
      (∀ x ∈ s, ∀ y ∈ s, x < y → c (x,y) < r) → MonoClique k c

theorem forcing_of_tail (ramsey : RamseySupplier) (a : ℕ → ℝ) (test : TailTest a) :
    DecayRamsey a := by
  classical
  intro k hk
  obtain ⟨r,hr,u,hu,hpartial⟩ := test (2*k) (by omega) 2
  have hr2 : 2 ≤ r := by omega
  have u0 : 0 ≤ u := by simpa using hpartial r
  obtain ⟨M,hM,hm,force⟩ := ramsey r k hr2 hk
  refine ⟨M,?_⟩
  intro n hn c budget
  by_contra no
  let late := (edges n).filter fun e => r ≤ c e
  have hit : ∀ s : Finset (Fin n), s.card = M → ∃ e ∈ late, e.1 ∈ s ∧ e.2 ∈ s := by
    intro s hs
    by_contra! fail
    apply no (force n c s hs ?_)
    intro x hx y hy hxy
    by_contra! high
    exact fail (x,y) (Finset.mem_filter.mpr ⟨by simpa [edges] using hxy,high⟩) hx hy
  have lower := finite_density hM hn late (Finset.filter_subset _ _) hit
  have lreal : (n.choose 2 : ℝ) ≤ (late.card : ℝ) * (M.choose 2 : ℝ) := by exact_mod_cast lower
  have upper := late_budget a c r u budget hpartial
  change (late.card : ℝ) ≤ u*(edges n).card at upper
  have esc : ((edges n).card : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast edge_count_le n
  have cm : M.choose 2 ≤ M*M := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have cp : M.choose 2 ≤ r^((2*k)*r) := by
    calc
      _ ≤ M*M := cm
      _ ≤ r^(r*k)*r^(r*k) := Nat.mul_le_mul hm hm
      _ = _ := by rw [← pow_add]; congr 1; ring
  have p0 : (0:ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hM.trans hn)
  have cp' : (M.choose 2 : ℝ) ≤ (r : ℝ)^((2*k)*r) := by exact_mod_cast cp
  have ur := mul_lt_mul_of_pos_right hu p0
  have est := mul_le_mul (upper.trans (mul_le_mul_of_nonneg_left esc u0)) cp'
    (show (0:ℝ) ≤ (M.choose 2 : ℝ) by positivity) (by positivity)
  nlinarith

end DecayClassification
