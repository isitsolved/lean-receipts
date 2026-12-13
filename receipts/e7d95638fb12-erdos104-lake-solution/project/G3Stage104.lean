import G3Select104

/-! Finite typical-layer tests for §8, including the D4 tightness charges.
D2 and C4 are not re-proved here; optional exceptional sets must supply
their own bad-length budgets. -/

namespace Erdos104.Sampling.Sweep
open Finset Filter Erdos104.OrderDet
open scoped Classical
noncomputable section

variable {X P J : Type} [Fintype X]

def tail (μ : Law X) (z : X → ℝ) (K η : ℝ) (h : ℝ) :=
  0 < h ∧ η < μ.mass (fun x => K*h < |z x|)

def markers (z : X → ℝ) (K : ℝ) : Finset ℝ :=
  insert 0 (univ.image fun x => |z x|/K)

theorem tail_spread {L : Finset Tile} (G : Grid L)
    (z : X → ℝ) {K : ℝ} (pos : 0 < K) (sub : ∀ i ∈ L, avoids (markers z K) i)
    (plus : ∀ i ∈ L, 0 < mid i) (x : X) :
    (∑ i ∈ L, len i * (if K*mid i < |z x| then 1 else 0)) ≤ |z x|/K := by
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,← sub_zero (|z x|/K)]
  apply pack (G.smaller (filter_subset _ _)) _ _ (by positivity)
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  have a := sub i hi 0 (mem_insert_self _ _)
  have b := sub i hi (|z x|/K) (mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
  have q := mid_bound (G.pos i hi)
  have r : mid i < |z x|/K := (lt_div_iff₀ pos).mpr (by rwa [mul_comm])
  exact ⟨a.resolve_right ((plus i hi).trans q.2).not_ge,
    b.resolve_left (q.1.trans r).not_ge⟩

theorem tail_calibrated (μ : Law X) (z : X → ℝ) {K η : ℝ} (pos : 0 < K) (hp : 0 < η) :
    Calibrated (tail μ z K η) (μ.avg (fun x => |z x|) / (K*η)) := by
  constructor
  · refine ⟨markers z K,?_⟩
    rintro i hi s t hs ht ⟨h0,h⟩
    have p := (hi 0 (mem_insert_self _ _)).resolve_right (h0.trans hs.2).not_ge
    refine ⟨p.trans_lt ht.1,h.trans_le (μ.mono ?_)⟩
    intro x hx
    have q : s < |z x|/K := (lt_div_iff₀ pos).mpr (by rwa [mul_comm])
    have a := hi (|z x|/K) (mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
    have r := a.resolve_left (hs.1.trans q).not_ge
    exact (mul_comm K t).trans_lt ((lt_div_iff₀ pos).mp (ht.2.trans_le r))
  · intro L G bad
    obtain ⟨Z,H,e,sub⟩ := refine_grid (markers z K) G
    have hz (i : Tile) (hi : i ∈ Z) : tail μ z K η (mid i) := by
      obtain ⟨j,hj,r⟩ := (sub i hi).1
      have h := mid_bound (H.pos i hi)
      exact bad j hj _ ⟨r.1.trans_lt h.1,h.2.trans_le r.2⟩
    rw [← e]
    have h : (∑ i ∈ Z, len i)*η ≤ μ.avg (fun x => |z x| / K) := by
      rw [sum_mul]
      calc
        _ ≤ ∑ i ∈ Z, len i * μ.mass (fun x => K*mid i < |z x|) := sum_le_sum
          fun i hi => mul_le_mul_of_nonneg_left (hz i hi).2.le (sub_nonneg.mpr (H.pos i hi).le)
        _ ≤ _ := by
          simp only [← Law.avg_yes,← Law.avg_smul,← Law.avg_sum]
          apply μ.avg_mono
          intro x
          exact tail_spread H z pos (fun _ h => (sub _ h).2) (fun _ h => (hz _ h).1) x
    have eq : μ.avg (fun x => |z x|/K) = μ.avg (fun x => |z x|)/K := by
      simp only [div_eq_mul_inv,mul_comm _ K⁻¹,Law.avg_smul]
    rw [eq] at h
    rw [← div_div,le_div_iff₀ hp]
    exact h

/-- Cumulative cost over a finite set of places, before normalization by S. -/
def Budgeted (S : Finset P) (bad : P → ℝ → Prop) (B : ℝ) : Prop :=
  ∃ cost : P → ℝ, (∀ p ∈ S, Calibrated (bad p) (cost p)) ∧ ∑ p ∈ S, cost p ≤ B

theorem Budgeted.none (S : Finset P) : Budgeted S (fun _ _ => False) 0 := by
  refine ⟨fun _ => 0,?_,by simp⟩
  intro p _
  refine ⟨⟨∅,by simp⟩,?_⟩
  intro L G bad
  have e : L = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun i h => bad i h (mid i) (mid_bound (G.pos i h)))
  rw [e,sum_empty]

theorem Budgeted.merge {S : Finset P} (T : Finset J) (test : J → P → ℝ → Prop)
    (b : J → ℝ) (h : ∀ j ∈ T, Budgeted S (test j) (b j)) :
    Budgeted S (fun p s => ∃ j ∈ T, test j p s) (∑ j ∈ T, b j) := by
  have a : ∀ j, ∃ cost : P → ℝ, j ∈ T →
      (∀ p ∈ S, Calibrated (test j p) (cost p)) ∧ ∑ p ∈ S, cost p ≤ b j := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨c,u⟩ := h j hj
      exact ⟨c,fun _ => u⟩
    · exact ⟨0,fun u => (hj u).elim⟩
  choose cost H using a
  refine ⟨fun p => ∑ j ∈ T, cost j p,?_,?_⟩
  · intro p hp
    exact Calibrated.combine T (fun j => test j p) (fun j => cost j p)
      (fun j hj => (H j hj).1 p hp)
  · rw [sum_comm]
    exact sum_le_sum fun j hj => (H j hj).2

theorem Budgeted.tails {S : Finset P} (μ : Law X) (z : P → X → ℝ)
    {K η M : ℝ} (pos : 0 < K) (hp : 0 < η)
    (moment : (∑ p ∈ S, μ.avg (fun x => |z p x|)) ≤ M) :
    Budgeted S (fun p => tail μ (z p) K η) (M/(K*η)) := by
  refine ⟨fun p => μ.avg (fun x => |z p x|)/(K*η),fun _ _ => tail_calibrated μ _ pos hp,?_⟩
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right moment (by positivity)

theorem Budgeted.affine {K : Type} [Field K] {S : Finset P} (μ : Law X)
    (v : P → LocalOrder K) (f g : X → K)
    (a b d e : P → ℝ) {δ C M : ℝ} (pos : 0 < δ) (nn : 0 ≤ C)
    (slope : ∀ p ∈ S, a p ≠ 0 ∧ d p ≠ 0 ∧ 1/|a p|+1/|d p| ≤ C)
    (bd : ∀ p ∈ S, BddAbove (lengths μ (δ/2) (v p) f g))
    (mass : ∑ p ∈ S, width μ (δ/2) (v p) f g ≤ M) :
    Budgeted S (fun p s => atypical μ (v p) f g (a p*s+b p) (d p*s+e p) δ)
      (5*C*M/δ^2) := by
  let w := fun p => width μ (δ/2) (v p) f g
  refine ⟨fun p => 5*(1/|a p|+1/|d p|)*w p/δ^2,?_,?_⟩
  · intro p hp
    exact calibrated μ (v p) f g (slope p hp).1 (slope p hp).2.1 pos (bd p hp)
  · calc
      _ ≤ ∑ p ∈ S, 5*C*w p/δ^2 := by
        apply sum_le_sum
        intro p hp
        have hn : 0 ≤ w p :=
          le_csSup (bd p hp) (show 0 ∈ lengths μ (δ/2) (v p) f g from Or.inl rfl)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (slope p hp).2.2 (by norm_num)) hn) (sq_nonneg _)
      _ ≤ _ := by
        simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left mass (by positivity)) (by positivity)

theorem Budgeted.pick {S : Finset P} {test : P → ℝ → Prop} {B : ℝ}
    (h : Budgeted S test B) (L : P → Finset Tile) (grid : ∀ p ∈ S, Grid (L p))
    (room : B < ∑ p ∈ S, ∑ i ∈ L p, len i) (E : P → Finset ℝ) :
    ∃ p ∈ S, ∃ i ∈ L p, ∃ s, free i s ∧ s ∉ E p ∧ ¬ test p s := by
  obtain ⟨cost,info,le⟩ := h
  obtain ⟨p,hp,hp'⟩ := exists_lt_of_sum_lt (le.trans_lt room)
  exact ⟨p,hp,avoid_finite (grid p hp) (info p hp) hp' (E p)⟩

theorem Budgeted.add {S : Finset P} {f g : P → ℝ → Prop} {b c : ℝ}
    (u : Budgeted S f b) (v : Budgeted S g c) :
    Budgeted S (fun p s => f p s ∨ g p s) (b+c) := by
  let Q := fun j : Bool => if j then g else f
  let a := fun j : Bool => if j then c else b
  have h := Budgeted.merge (S:=S) univ Q a (by
    intro j _
    cases j
    · exact u
    · exact v)
  simpa [Q,a,Fintype.sum_bool,or_comm,add_comm] using h

/-- The interval geometry alone does not prove the required smallness.
Here each cost, including any D2 or C4 exceptional lengths, is explicit.
Use Budgeted.none for a class that is only needed upstream and has no
bad event to discard during layer selection. -/
theorem finite_stage {S : Finset P} (L : P → Finset Tile) (grid : ∀ p ∈ S, Grid (L p))
    (E : P → Finset ℝ) {D2 C4 : P → ℝ → Prop} {bD bC : ℝ}
    (d2 : Budgeted S D2 bD) (c4 : Budgeted S C4 bC)
    (tests tails : J → P → ℝ → Prop) (cost fees : J → ℝ) (T : Finset J)
    (ht : ∀ j ∈ T, Budgeted S (tests j) (cost j)) (hd : ∀ j ∈ T, Budgeted S (tails j) (fees j))
    (room : bD+bC+(∑ j ∈ T, cost j)+(∑ j ∈ T, fees j) <
      ∑ p ∈ S, ∑ i ∈ L p, len i) :
    ∃ p ∈ S, ∃ i ∈ L p, ∃ s, free i s ∧ s ∉ E p ∧ ¬D2 p s ∧ ¬C4 p s ∧
      ∀ j ∈ T, ¬tests j p s ∧ ¬tails j p s := by
  have h := ((d2.add c4).add (Budgeted.merge T tests cost ht)).add
    (Budgeted.merge T tails fees hd)
  obtain ⟨p,hp,i,hi,s,openCell,avoid,no⟩ := h.pick L grid room E
  refine ⟨p,hp,i,hi,s,openCell,avoid,?_,?_,?_⟩
  · exact fun e => no (Or.inl (Or.inl (Or.inl e)))
  · exact fun e => no (Or.inl (Or.inl (Or.inr e)))
  · intro j hj
    exact ⟨fun e => no (Or.inl (Or.inr ⟨j,hj,e⟩)), fun e => no (Or.inr ⟨j,hj,e⟩)⟩

/-- If every fixed finite prefix eventually fits, choose a single
sequence of witnesses passing each fixed test eventually. No sum over
a countably infinite collection of o(S) costs is taken. -/
theorem diagonal {Y : ℕ → Type} [∀ n, Nonempty (Y n)]
    (pass : ∀ n, Y n → ℕ → Prop)
    (finite : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ y : Y n, ∀ j < k, pass n y j) :
    ∃ y : ∀ n, Y n, ∀ j, ∀ᶠ n in atTop, pass n (y n) j := by
  let ok := fun n k => ∃ y : Y n, ∀ j < k, pass n y j
  let depth := fun n => Nat.findGreatest (ok n) n
  have h : ∀ n, ok n (depth n) := by
    intro n
    exact Nat.findGreatest_spec (Nat.zero_le n)
      (show ok n 0 from ⟨Classical.arbitrary _,fun j hj => (Nat.not_lt_zero j hj).elim⟩)
  choose y hy using h
  refine ⟨y,?_⟩
  intro j
  filter_upwards [finite (j+1),eventually_ge_atTop (j+1)] with n room hn
  exact hy n j (Nat.le_findGreatest hn (show ok n (j+1) from room))

end
end Erdos104.Sampling.Sweep
