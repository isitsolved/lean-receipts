import LeanAlgebra

/-! Sum the two-colour burning-interval weights at a fixed total wave profile. -/
noncomputable section
open Finset SandpileAlgebra
open scoped BigOperators

namespace SplitSandpile

/-- Weight of a sorted multiset of size c in an interval of width h,
including the empty multiset in an interval of width zero. -/
def qMult (q : ℝ) (h c : ℕ) : ℝ := gauss q (h + c - 1) c

def activeWeight (q x : ℝ) (p : ℕ) : ℝ := x^p * q^(tri p)

lemma mult_zero_imp {q : ℝ} {v : ℕ} (hv : 0 < v) : qMult q 0 v = 0 := by
  apply gover
  omega

lemma mult_one {q : ℝ} (hq : 1 < q) (v : ℕ) : qMult q 1 v = 1 := by
  simpa [qMult,show 1+v-1=v by omega] using gself hq v

/-- The independent and clique intervals of an ITC round merge into two
Gaussian factors, each of which touches one of the adjacent rounds. -/
lemma mult_merge {q : ℝ} (hq : 1 < q) (h b p : ℕ) :
    qMult q h b * qMult q (h+b) p = gauss q (b+p) p * qMult q h (b+p) := by
  cases h with
  | zero =>
    cases b with
    | zero => simp [qMult, gself hq]
    | succ b =>
      rw [mult_zero_imp (Nat.succ_pos _), mult_zero_imp (by omega)]
      simp
  | succ h =>
    have S (k : ℕ) : fac q k ≠ 0 := (fac_pos hq k).ne'
    simp only [qMult, show h+1+b-1=h+b by omega, show h+1+b+p-1=h+b+p by omega,
      show h+1+(b+p)-1=h+b+p by omega, gauss,
      if_pos (show b ≤ h+b by omega), if_pos (show p ≤ h+b+p by omega),
      if_pos (show p ≤ b+p by omega), if_pos (show b+p ≤ h+b+p by omega),
      show h+b-b=h by omega, show h+b+p-p=h+b by omega,
      show b+p-p=b by omega, show h+b+p-(b+p)=h by omega]
    field_simp [S]

def ctIntervals (q x : ℝ) (first : Bool) (u p b : ℕ) : ℝ :=
  activeWeight q x p * qMult q (if first then 1 else u) p *
    qMult q (if first then p+1 else p) b

def itIntervals (q x : ℝ) (h p b : ℕ) : ℝ :=
  activeWeight q x p * qMult q h b * qMult q (h+b) p

/-- Recursively sum over every split of each wave total into clique and
independent counts, retaining the true burning interval widths. -/
def ctFrom (q x : ℝ) (first : Bool) (u : ℕ) : List ℕ → ℝ
  | [] => 1
  | v :: rest => ∑ p ∈ range (v+1), ctIntervals q x first u p (v-p) * ctFrom q x false v rest

def itFrom (q x : ℝ) (h : ℕ) : List ℕ → ℝ
  | [] => 1
  | v :: rest => ∑ p ∈ range (v+1), itIntervals q x h p (v-p) * itFrom q x p rest

lemma ct_first_sum {q : ℝ} (hq : 1 < q) (x : ℝ) (u v : ℕ) :
    (∑ p ∈ range (v+1), ctIntervals q x true u p (v-p)) = P q x v := by
  rw [←qNewton hq x v]
  apply sum_congr rfl
  intro p hp
  have hpv : p ≤ v := by simpa using hp
  simp [ctIntervals, activeWeight, qMult, show p+1+(v-p)-1=v by omega,
    gsym q v p hpv, show 1+p-1=p by omega, gself hq]

lemma ct_edge_sum {q : ℝ} (_hq : 1 < q) (x : ℝ) (u v : ℕ) (hv : 0 < v) :
    (∑ p ∈ range (v+1), ctIntervals q x false u p (v-p)) = A q x u v := by
  rw [sum_range_succ']
  have zero : ctIntervals q x false u 0 (v-0) = 0 := by
    simp [ctIntervals, mult_zero_imp hv]
  rw [zero, add_zero, A]
  apply sum_congr rfl
  intro p hp
  have hpv : p < v := mem_range.mp hp
  have hm : qMult q (p+1) (v-(p+1)) = gauss q (v-1) p := by
    unfold qMult
    rw [show p+1+(v-(p+1))-1=v-1 by omega, show v-(p+1)=(v-1)-p by omega,
      gsym q (v-1) p (by omega)]
  change activeWeight q x (p+1) * qMult q u (p+1) * qMult q (p+1) (v-(p+1)) = _
  rw [hm]
  unfold activeWeight qMult
  rw [show u+(p+1)-1=u+p by omega]
  ring

lemma it_local {q : ℝ} (hq : 1 < q) (x : ℝ) (h v p : ℕ) (hp : p ≤ v) :
    itIntervals q x h p (v-p) = qMult q h v * (activeWeight q x p * gauss q v p) := by
  rw [itIntervals, mul_assoc, mult_merge hq, Nat.sub_add_cancel hp]
  ring

lemma it_edge_sum {q : ℝ} (x : ℝ) (u v : ℕ) (hv : 0 < v) :
    (∑ p ∈ range (u+1), (activeWeight q x p * gauss q u p) * qMult q p v) = B q x u v := by
  rw [sum_range_succ', mult_zero_imp hv, mul_zero, add_zero, B]
  apply sum_congr rfl
  intro p _
  simp only [qMult, activeWeight, show p+1+v-1=p+v by omega]

def ctEdges (q x : ℝ) (u : ℕ) : List ℕ → ℝ
  | [] => 1
  | v::ws => A q x u v * ctEdges q x v ws

def itEdges (q x : ℝ) (u : ℕ) : List ℕ → ℝ
  | [] => P q x u
  | v::ws => B q x u v * itEdges q x v ws

theorem ct_from_edges {q : ℝ} (hq : 1 < q) (x : ℝ) (u : ℕ) (ws : List ℕ)
    (hw : ∀ v ∈ ws, 0 < v) : ctFrom q x false u ws = ctEdges q x u ws := by
  induction ws generalizing u with
  | nil => rfl
  | cons v ws ih =>
    have hwv := hw v (by simp)
    have hwrest (j) (hj : j ∈ ws) := hw j (by simp [hj])
    simp only [ctFrom, ctEdges, ih v hwrest, ←sum_mul, ct_edge_sum hq x u v hwv]

theorem ct_first_edges {q : ℝ} (hq : 1 < q) (x : ℝ) (u v : ℕ) (ws : List ℕ)
    (hw : ∀ j ∈ ws, 0 < j) : ctFrom q x true u (v::ws) = P q x v * ctEdges q x v ws := by
  simp only [ctFrom, ct_from_edges hq x v ws hw, ←sum_mul, ct_first_sum hq]

theorem it_from_edges {q : ℝ} (hq : 1 < q) (x : ℝ) (h u : ℕ) (ws : List ℕ)
    (hw : ∀ j ∈ ws, 0 < j) :
    itFrom q x h (u::ws) = qMult q h u * itEdges q x u ws := by
  induction ws generalizing h u with
  | nil =>
    simp only [itFrom, mul_one, itEdges]
    rw [←qNewton hq x u, mul_sum]
    apply sum_congr rfl
    intro p hp
    exact it_local hq x h u p (by simpa using hp)
  | cons v ws ih =>
    have hwv := hw v (by simp)
    have hwrest (j) (hj : j ∈ ws) := hw j (by simp [hj])
    rw [itFrom, itEdges, ←it_edge_sum x u v hwv]
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [ih p v hwrest, it_local hq x h u p (by simpa using hp)]
    ring



theorem edge_product_identity {q : ℝ} (hq : 1 < q) (x : ℝ) (u : ℕ)
    (ws : List ℕ) (hw : ∀ j ∈ ws, 0 < j) :
    P q x u * ctEdges q x u ws = itEdges q x u ws := by
  induction ws generalizing u with
  | nil => simp [ctEdges, itEdges]
  | cons v ws ih =>
    have hv := hw v (by simp)
    have hwrest (j) (hj : j ∈ ws) := hw j (by simp [hj])
    rw [ctEdges, itEdges, ←mul_assoc, edge_identity hq x u v hv]
    calc
      _ = B q x u v * (P q x v * ctEdges q x v ws) := by ring
      _ = _ := by rw [ih v hwrest]

/-- Equality of the full two-colour interval-weight sums for the same
ordered wave profile, including the empty profile. -/
theorem fixed_profile_identity {q : ℝ} (hq : 1 < q) (x : ℝ)
    (ws : List ℕ) (hw : ∀ j ∈ ws, 0 < j) :
    ctFrom q x true 1 ws = itFrom q x 1 ws := by
  cases ws with
  | nil => rfl
  | cons u ws =>
    have hwrest (j) (hj : j ∈ ws) := hw j (by simp [hj])
    rw [ct_first_edges hq x 1 u ws hwrest, it_from_edges hq x 1 u ws hwrest,
      mult_one hq, one_mul, edge_product_identity hq x u ws hwrest]

end SplitSandpile


