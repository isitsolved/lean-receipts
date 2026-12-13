import LayerGram104
import ActualPlaces104
import G3Draw104
import OrderDet104

/-! Bernoulli estimates and the two witness orientations in G3. -/

namespace Erdos104.Sampling
open Finset UnitCircleNetwork.Chords
open scoped Classical
noncomputable section

namespace Law
variable {X S J : Type} [Fintype X] [Fintype S] [DecidableEq S] (μ : Law X)

def avg (g : X → ℝ) := ∑ x, μ.wt x * g x

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext h)

theorem avg_const (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,μ.total,one_mul]

theorem avg_add (f g : X → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : X → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_smul (a : ℝ) (f : X → ℝ) :
    μ.avg (fun x => a * f x) = a * μ.avg f := by
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem avg_sum (T : Finset J) (f : X → J → ℝ) :
    μ.avg (fun x => ∑ j ∈ T, f x j) = ∑ j ∈ T, μ.avg (fun x => f x j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x)

def yes (P : X → Prop) (x : X) : ℝ := if P x then 1 else 0

theorem avg_yes (P : X → Prop) : μ.avg (yes P) = μ.mass P := by
  simp only [avg,yes,mass,mul_ite,mul_one,mul_zero]

theorem marginal (i : S) (g : X → ℝ) :
    (μ.iid S).avg (fun ω => g (ω i)) = μ.avg g := by
  change (∑ ω, μ.density ω * g (ω i)) = _
  rw [μ.resample i (fun ω => g (ω i))]
  simp only [Function.update_self]
  exact (μ.iid S).avg_const _

theorem pair {i j : S} (ne : i ≠ j) (g : X → X → ℝ) :
    (μ.iid S).avg (fun ω => g (ω i) (ω j)) = μ.avg (fun y => μ.avg (fun x => g x y)) := by
  change (∑ ω, μ.density ω * g (ω i) (ω j)) = _
  rw [μ.resample i (fun ω => g (ω i) (ω j))]
  simp only [Function.update_self,Function.update_of_ne ne.symm]
  exact μ.marginal j (fun y => μ.avg (fun x => g x y))

def good (P : X → Prop) (x : X) := yes P x - μ.mass P

theorem centered (P : X → Prop) : μ.avg (μ.good P) = 0 := by
  rw [show μ.good P = (fun x => yes P x - μ.mass P) from rfl,
    avg_sub,avg_yes,avg_const,sub_self]

theorem uncorrelated {i j : S} (ne : i ≠ j) (P : X → Prop) :
    (μ.iid S).avg (fun ω => μ.good P (ω i)*μ.good P (ω j)) = 0 := by
  rw [μ.pair ne (fun x y => μ.good P x * μ.good P y)]
  have h : ∀ y, μ.avg (fun x => μ.good P x * μ.good P y) = 0 := by
    intro y
    simp only [mul_comm _ (μ.good P y),avg_smul,centered,mul_zero]
  simp only [h,avg_const]

theorem bernoulli (i : S) (P : X → Prop) :
    (μ.iid S).avg (fun ω => μ.good P (ω i)*μ.good P (ω i)) ≤ 1 := by
  rw [μ.marginal i (fun x => μ.good P x * μ.good P x)]
  apply le_trans _ (μ.avg_const 1).le
  apply μ.avg_mono
  intro x
  have h : 0 ≤ yes P x ∧ yes P x ≤ 1 := by unfold yes; split <;> norm_num
  have h' : -1 ≤ μ.good P x ∧ μ.good P x ≤ 1 := by
    unfold good
    constructor <;> linarith only [μ.mass_nonneg P,μ.mass_le_one P,h]
  nlinarith only [h']

theorem variance [Fintype J] (t : J → S) (inj : Function.Injective t) (P : X → Prop) :
    (μ.iid S).avg (fun ω => (∑ j, μ.good P (ω (t j)))^2) ≤ Fintype.card J := by
  simp only [sq,sum_mul_sum,avg_sum]
  apply le_trans (b := ∑ _ : J, (1:ℝ)) _ (by simp)
  apply sum_le_sum
  intro j _
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · exact μ.bernoulli _ _
  · intro k _ h
    exact μ.uncorrelated (fun e => h (inj e).symm) P

variable [Fintype J]
def hits (t : J → S) (P : X → Prop) (ω : S → X) := univ.filter (fun j => P (ω (t j)))

omit [Fintype S] [DecidableEq S] in
theorem hit_count (t : J → S) (P : X → Prop) (ω : S → X) :
    (∑ j, μ.good P (ω (t j))) =
      ((hits t P ω).card:ℝ) - Fintype.card J * μ.mass P := by
  simp only [good,yes,sum_sub_distrib,sum_boole,hits,sum_const,card_univ,nsmul_eq_mul]

def close (t : J → S) (P : X → Prop) (δ : ℝ) (ω : S → X) : Prop :=
  |((hits t P ω).card:ℝ) - Fintype.card J * μ.mass P| ≤ δ * Fintype.card J / 10

theorem close_fail (t : J → S) (inj : Function.Injective t)
    (P : X → Prop) {δ : ℝ} (pos : 0 < δ)
    (size : 1200 ≤ δ^2 * Fintype.card J) :
    (μ.iid S).mass (fun ω => ¬ μ.close t P δ ω) ≤ 1/12 := by
  let n := (Fintype.card J:ℝ)
  let c := δ*n/10
  let bad := fun ω => ¬ μ.close t P δ ω
  let ν := μ.iid S
  have hn : 0 < n := by
    change 1200 ≤ δ^2*n at size
    by_contra! h
    linarith only [size,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) h]
  have hc : 0 < c := by unfold c; positivity
  have hh : c^2*ν.mass bad ≤ n := by
    rw [← ν.avg_yes bad,← ν.avg_smul]
    apply le_trans _ (μ.variance t inj P)
    apply ν.avg_mono
    intro ω
    by_cases h : bad ω
    · change ¬ |_ - _| ≤ c at h
      have h' := pow_le_pow_left₀ hc.le (le_of_not_ge h) 2
      rw [sq_abs] at h'
      rw [μ.hit_count,yes,if_pos (show bad ω from h),mul_one]
      exact h'
    · rw [yes,if_neg h,mul_zero]
      exact sq_nonneg _
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  apply hh.trans
  change 1200 ≤ δ^2*n at size
  unfold c
  linarith only [mul_le_mul_of_nonneg_right size hn.le]

theorem complement (P : X → Prop) :
    μ.mass P + μ.mass (fun x => ¬ P x) = 1 := by
  unfold mass
  rw [← sum_add_distrib,← μ.total]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

end Law

variable {X D F : Type} [Fintype D] [DecidableEq D] [Fintype X] [Field F]

def row (i : D × D) : Slots D := Sum.inl i
def left (i : D) : Slots D := Sum.inr (Sum.inl i)
def right (i : D) : Slots D := Sum.inr (Sum.inr i)

/-- A separate event for each place or witness; no simultaneous
claim across different places is used. -/
theorem likely (μ : Law X) {δ : ℝ} (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D)
    (R : (Slots D → X) → Prop) (fail : (μ.iid (Slots D)).mass (fun ω => ¬ R ω) ≤ 1/4)
    (P A B : X → Prop) :
    1/2 ≤ (μ.iid (Slots D)).mass
      (fun ω => R ω ∧ μ.close row P δ ω ∧ μ.close left A δ ω ∧ μ.close right B δ ω) := by
  let ν := μ.iid (Slots D)
  let pp := fun ω => μ.close (row (D:=D)) P δ ω
  let aa := fun ω => μ.close (left (D:=D)) A δ ω
  let bb := fun ω => μ.close (right (D:=D)) B δ ω
  have size' : 1200 ≤ δ^2 * Fintype.card (D × D) := by
    rw [Fintype.card_prod]
    apply size.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact_mod_cast (show Fintype.card D ≤ Fintype.card D * Fintype.card D by
      exact Nat.le_mul_self _)
  have hp : ν.mass (fun ω => ¬ pp ω) ≤ 1/12 :=
    μ.close_fail row (fun {_ _} h => Sum.inl.inj h) P pos size'
  have ha : ν.mass (fun ω => ¬ aa ω) ≤ 1/12 :=
    μ.close_fail left (fun {_ _} h => Sum.inl.inj (Sum.inr.inj h)) A pos size
  have hb : ν.mass (fun ω => ¬ bb ω) ≤ 1/12 :=
    μ.close_fail right (fun {_ _} h => Sum.inr.inj (Sum.inr.inj h)) B pos size
  have h := (ν.union (fun ω => ¬ R ω)
    (fun ω => ¬ pp ω ∨ ¬ aa ω ∨ ¬ bb ω)).trans
      (add_le_add fail ((ν.union _ _).trans (add_le_add hp
        ((ν.union _ _).trans (add_le_add ha hb)))))
  let good := fun ω => R ω ∧ pp ω ∧ aa ω ∧ bb ω
  have e : ν.mass (fun ω => ¬ good ω) ≤ 1/4 + (1/12 + (1/12+1/12)) := by
    apply le_trans _ h
    apply ν.mono
    intro ω
    simp only [good,not_and_or]
    exact id
  change 1/2 ≤ ν.mass good
  linarith only [e,ν.complement good]

omit [DecidableEq D] in
theorem counts (μ : Law X) {δ : ℝ} (P A B : X → Prop)
    (ω : Slots D → X) (hp : μ.close row P δ ω)
    (ha : μ.close left A δ ω) (hb : μ.close right B δ ω) :
    let d := (Fintype.card D:ℝ)
    let m := ((Law.hits row P ω).card:ℝ)
    let n := ((Law.hits left A ω).card:ℝ) * (Law.hits right B ω).card
    (μ.mass A*μ.mass B + δ ≤ μ.mass P → n + δ*d^2/2 ≤ m) ∧
    (μ.mass P + δ ≤ μ.mass A*μ.mass B → m + δ*d^2/2 ≤ n) := by
  let d := (Fintype.card D:ℝ)
  let a := ((Law.hits left A ω).card:ℝ)
  let b := ((Law.hits right B ω).card:ℝ)
  let m := ((Law.hits row P ω).card:ℝ)
  have hn : 0 ≤ d := Nat.cast_nonneg _
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have h1 : b ≤ d := by unfold b d; exact_mod_cast (Law.hits right B ω).card_le_univ
  have pa : 0 ≤ μ.mass A := μ.mass_nonneg _
  have qa : μ.mass A ≤ 1 := μ.mass_le_one _
  change |a-d*μ.mass A| ≤ δ*d/10 at ha
  change |b-d*μ.mass B| ≤ δ*d/10 at hb
  unfold Law.close at hp
  rw [Fintype.card_prod,Nat.cast_mul] at hp
  change |m-d*d*μ.mass P| ≤ δ*(d*d)/10 at hp
  have e : 0 ≤ δ*d/10 := (abs_nonneg _).trans ha
  obtain ⟨a1,a2⟩ := abs_le.mp ha
  obtain ⟨b1,b2⟩ := abs_le.mp hb
  obtain ⟨m1,m2⟩ := abs_le.mp hp
  have h2 := mul_nonneg hn pa
  have va := mul_le_mul_of_nonneg_left h1 e
  have vb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn qa) e
  have ve := mul_nonneg e hn
  change (_ → a*b+δ*d^2/2 ≤ m) ∧ (_ → m+δ*d^2/2 ≤ a*b)
  constructor
  · intro gap
    linarith only [m1,va,vb,ve,mul_le_mul_of_nonneg_right a2 h0,
      mul_le_mul_of_nonneg_right b2 h2,mul_le_mul_of_nonneg_left gap (sq_nonneg d)]
  · intro gap
    linarith only [m2,va,vb,ve,mul_le_mul_of_nonneg_right a1 h0,
      mul_le_mul_of_nonneg_right b1 h2,mul_le_mul_of_nonneg_left gap (sq_nonneg d)]

open OrderDet OrderDet.LocalOrder

variable {K : Type} [Field K] {v : LocalOrder K}

def disk (v : LocalOrder K) (x : X → K) (α : ℝ) (i : X) := v.inside α (x i)

def gap (μ : Law X) (v : LocalOrder K) (x y : X → K) (α β t δ : ℝ) : Prop :=
  μ.mass (disk v x α)*μ.mass (disk v y β) + δ ≤
    μ.mass (fun i => disk v x (α+t) i ∧ disk v y (β+t) i) ∨
  μ.mass (fun i => disk v x α i ∧ disk v y β i) + δ ≤
    μ.mass (disk v x (α+t))*μ.mass (disk v y (β+t))

/-- One local recentering of a sampled matrix. An absolute center and an
opposite gauge factor are immaterial in the count argument. -/
structure Matches (s : Sample v D) (x y : X → K) (ω : Slots D → X) : Prop where
  rowx : ∀ i, s.x i = x (ω (row i))
  rowy : ∀ i, s.y i = y (ω (row i))
  ax : ∀ u, s.a u = -x (ω (left u))
  by' : ∀ u, s.b u = -y (ω (right u))

omit [Fintype X] in
theorem hits_iff {S J : Type} [Fintype J] {t : J → S} {P : X → Prop} {ω : S → X} {j : J} :
    j ∈ Law.hits t P ω ↔ P (ω (t j)) := by simp [Law.hits]

theorem inside_neg (v : LocalOrder K) (α : ℝ) (z : K) :
    v.inside α (-z) ↔ v.inside α z := by simp only [inside,neg_eq_zero,v.neg]

def Pays (v : LocalOrder K) (x y : X → K) (t δ : ℝ) (ω : Slots D → X) : Prop :=
  ∀ s : Sample v D, Matches s x y ω → s.base.det ≠ 0 →
    δ^2*(Fintype.card D:ℝ)^3*t/128 ≤ (v.ord s.matrix.det : ℝ)

theorem likely_payment (μ : Law X) {δ : ℝ} (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D) (large : 32 ≤ δ*Fintype.card D)
    (R : (Slots D → X) → Prop) (fail : (μ.iid (Slots D)).mass (fun ω => ¬ R ω) ≤ 1/4)
    (x y : X → K) {α β t : ℝ} (ht : 0 ≤ t)
    (g : gap μ v x y α β t δ) :
    1/2 ≤ (μ.iid (Slots D)).mass (fun ω => R ω ∧ Pays v x y t δ ω) := by
  rcases g with hg|hg
  · let A := disk v x α
    let B := disk v y β
    let P := fun i => disk v x (α+t) i ∧ disk v y (β+t) i
    apply (likely μ pos size R fail P A B).trans
    apply (μ.iid (Slots D)).mono
    rintro ω ⟨hr,hp,ha,hb⟩
    refine ⟨hr,?_⟩
    intro s hs nd
    apply s.discrepancy (α:=α) (β:=β) nd ht large
    left
    refine ⟨Law.hits row P ω,Law.hits left A ω,Law.hits right B ω,?_,?_,?_,
      (counts μ P A B ω hp ha hb).1 hg⟩
    · intro i hi
      rw [hs.rowx,hs.rowy]
      rw [hits_iff] at hi
      exact hi
    · intro u hu
      rw [hs.ax,inside_neg]
      exact fun h => hu (hits_iff.mpr h)
    · intro u hu
      rw [hs.by',inside_neg]
      exact fun h => hu (hits_iff.mpr h)
  · let A := disk v x (α+t)
    let B := disk v y (β+t)
    let U := disk v x α
    let V := disk v y β
    let P := fun i => U i ∧ V i
    apply (likely μ pos size R fail P A B).trans
    apply (μ.iid (Slots D)).mono
    rintro ω ⟨hr,hp,ha,hb⟩
    refine ⟨hr,?_⟩
    intro s hs nd
    apply s.discrepancy (α:=α) (β:=β) nd ht large
    right
    have eq : Law.hits row U ω ∩ Law.hits row V ω = Law.hits row P ω := by
      ext i
      simp only [mem_inter,hits_iff,P]
    refine ⟨Law.hits row U ω,Law.hits row V ω,Law.hits left A ω,Law.hits right B ω,
      ?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [hs.rowx]
      exact fun h => hi (hits_iff.mpr h)
    · intro i hi
      rw [hs.rowy]
      exact fun h => hi (hits_iff.mpr h)
    · intro u hu
      rw [hs.ax,inside_neg]
      rw [hits_iff] at hu
      exact hu
    · intro u hu
      rw [hs.by',inside_neg]
      rw [hits_iff] at hu
      exact hu
    · rw [eq]
      exact (counts μ P A B ω hp ha hb).2 hg

end
end Erdos104.Sampling

/-! Finite weighted accounting. No conditioning or simultaneous positive
probability over different places is required. -/

namespace Erdos104.Sampling
open Finset Matrix UnitCircleNetwork.Chords OrderDet OrderDet.LocalOrder
open scoped Classical
noncomputable section

variable {K X D P : Type} [Field K] [Fintype X] [Fintype D] [DecidableEq D]

def pairBill (W : ℝ) (J : X → X → ℝ) (ω : Slots D → X) : ℝ :=
  ∑ i, (W + (∑ u, J (ω (row i)) (ω (left u))) +
    (∑ u, J (ω (row i)) (ω (right u))))

omit [Fintype X] [DecidableEq D] in
theorem pairBill_nn {W : ℝ} {J : X → X → ℝ} (hW : 0 ≤ W)
    (hJ : ∀ x y, 0 ≤ J x y) (ω : Slots D → X) : 0 ≤ pairBill W J ω :=
  sum_nonneg fun _ _ => add_nonneg (add_nonneg hW (sum_nonneg fun _ _ => hJ _ _))
    (sum_nonneg fun _ _ => hJ _ _)

theorem pair_cap (μ : Law X) {m : ℝ} (small : ∀ x, μ.wt x ≤ m)
    (J : X → X → ℝ) (hJ : ∀ x y, 0 ≤ J x y) :
    μ.avg (fun y => μ.avg (fun x => J x y)) ≤ m^2 * ∑ x, ∑ y, J x y := by
  unfold Law.avg
  rw [sum_comm (f := J)]
  simp only [mul_sum]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro x _
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (small y) (small x)
    (μ.nn x) (μ.cap_nn small)) (hJ x y)

theorem pairBill_avg (μ : Law X) {m : ℝ} (small : ∀ x, μ.wt x ≤ m)
    (W : ℝ) (J : X → X → ℝ) (hJ : ∀ x y, 0 ≤ J x y) :
    (μ.iid (Slots D)).avg (pairBill W J) ≤ (Fintype.card D:ℝ)^2 * W +
      2*(Fintype.card D:ℝ)^3*m^2*(∑ x, ∑ y, J x y) := by
  let q := μ.avg (fun y => μ.avg (fun x => J x y))
  let ν := μ.iid (Slots D)
  have l : ∀ (i : D × D) (u : D), ν.avg (fun ω => J (ω (row i)) (ω (left u))) = q :=
    fun _ _ => μ.pair (by simp [row,left]) _
  have r : ∀ (i : D × D) (u : D), ν.avg (fun ω => J (ω (row i)) (ω (right u))) = q :=
    fun _ _ => μ.pair (by simp [row,right]) _
  have eq : ν.avg (pairBill W J) =
      (Fintype.card D:ℝ)^2 * W + 2*(Fintype.card D:ℝ)^3*q := by
    unfold pairBill
    simp only [Law.avg_sum,Law.avg_add,Law.avg_const,l,r,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Nat.cast_mul]
    ring
  rw [eq,mul_assoc (2*(Fintype.card D:ℝ)^3)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pair_cap μ small J hJ)
    (by positivity)) _

def amount (D : Type) [Fintype D] (c δ t : ℝ) : ℝ := c*(δ^2*(Fintype.card D:ℝ)^3*t/128)

def credit (v : LocalOrder K) (x y : X → K) (c t δ : ℝ)
    (R : (Slots D → X) → Prop) (ω : Slots D → X) : ℝ :=
  amount D c δ t * Law.yes (fun σ => R σ ∧ Pays v x y t δ σ) ω

theorem credit_avg (μ : Law X) {c δ : ℝ} (hc : 0 ≤ c) (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D) (large : 32 ≤ δ*Fintype.card D)
    (R : (Slots D → X) → Prop) (fail : (μ.iid (Slots D)).mass (fun ω => ¬ R ω) ≤ 1/4)
    (v : LocalOrder K) (x y : X → K) {t : ℝ} (ht : 0 ≤ t)
    (witness : 0 < t → ∃ α β, gap μ v x y α β t δ) :
    amount D c δ t * (1/2) ≤ (μ.iid (Slots D)).avg (credit v x y c t δ R) := by
  unfold credit
  rw [Law.avg_smul,Law.avg_yes]
  rcases eq_or_lt_of_le ht with h|h
  · simp [amount,← h]
  obtain ⟨α,β,hg⟩ := witness h
  exact mul_le_mul_of_nonneg_left (likely_payment μ pos size large R fail x y ht hg)
    (by unfold amount; positivity)

theorem finite_bound (μ : Law X) {m : ℝ} (small : ∀ x, μ.wt x ≤ m)
    {c δ : ℝ} (hc : 0 ≤ c) (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D) (large : 32 ≤ δ*Fintype.card D)
    (R : (Slots D → X) → Prop) (fail : (μ.iid (Slots D)).mass (fun ω => ¬ R ω) ≤ 1/4)
    (S : Finset P) (v : P → LocalOrder K) (x y : P → X → K) (t : P → ℝ)
    (ht : ∀ p ∈ S, 0 ≤ t p)
    (witness : ∀ p ∈ S, 0 < t p → ∃ α β, gap μ (v p) (x p) (y p) α β (t p) δ)
    {W : ℝ} {J : X → X → ℝ} (hW : 0 ≤ W) (hJ : ∀ i j, 0 ≤ J i j)
    (bill : ∀ ω, R ω → (∑ p ∈ S, credit (v p) (x p) (y p) c (t p) δ R ω) ≤ pairBill W J ω) :
    c*δ^2*(Fintype.card D:ℝ)^3*(∑ p ∈ S, t p)/256 ≤
      (Fintype.card D:ℝ)^2 * W + 2*(Fintype.card D:ℝ)^3*m^2*(∑ i, ∑ j, J i j) := by
  let ν := μ.iid (Slots D)
  let earn := fun ω p => credit (v p) (x p) (y p) c (t p) δ R ω
  calc
    _ = ∑ p ∈ S, amount D c δ (t p) * (1/2) := by
      unfold amount
      rw [div_eq_mul_inv,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ p ∈ S, ν.avg (fun ω => earn ω p) := sum_le_sum fun p hp =>
      credit_avg μ hc pos size large R fail (v p) (x p) (y p) (ht p hp) (witness p hp)
    _ = ν.avg (fun ω => ∑ p ∈ S, earn ω p) := (ν.avg_sum S earn).symm
    _ ≤ ν.avg (pairBill W J) := by
      apply ν.avg_mono
      intro ω
      by_cases hr : R ω
      · exact bill ω hr
      · simpa [earn,credit,Law.yes,hr] using pairBill_nn hW hJ ω
    _ ≤ _ := pairBill_avg μ small W J hJ

/-- For each row choose a pair of anchors maximizing the sum of the two
orders. The corresponding product normalizes the row, without choosing a
uniformizer or adjoining an element of order one. -/
def entries (z : X → Pt K) (ω : Slots D → X) (i j : D × D) :=
  ((z (ω (row i))).1 - (z (ω (left j.1))).1) *
    ((z (ω (row i))).2 - (z (ω (right j.2))).2)

def global (z : X → Pt K) (ω : Slots D → X) :=
  raw (xa z ω) (ya z ω) (pts z ω)

def dx (z : X → Pt K) (a : K) (i : X) := (z i).1 - a
def dy (z : X → Pt K) (b : K) (i : X) := (z i).2 - b

omit [Fintype X] [Fintype D] [DecidableEq D] in
theorem denominators {z : X → Pt K} (sep : separated z)
    {ω : Slots D → X} (inj : Function.Injective ω) (i : D × D) (u : D) :
    (z (ω (row i))).1 - (z (ω (left u))).1 ≠ 0 ∧
    (z (ω (row i))).2 - (z (ω (right u))).2 ≠ 0 := by
  constructor
  · apply sub_ne_zero.mpr
    intro h
    have eq := inj (sep.1 h)
    cases eq
  · apply sub_ne_zero.mpr
    intro h
    have eq := inj (sep.2 h)
    cases eq

omit [Fintype X] [DecidableEq D] in
theorem realize (v : LocalOrder K) {z : X → Pt K} (sep : separated z)
    {ω : Slots D → X} (inj : Function.Injective ω) (a b : K) :
    ∃ (s : Sample v D) (pick : D × D → D × D),
      Matches s (dx z a) (dy z b) ω ∧ s.base = global z ω ∧
      ∀ i, s.r i = entries z ω i (pick i) := by
  have best : ∀ i : D × D, ∃ j : D × D,
      ∀ k, v.ord (entries z ω i k) ≤ v.ord (entries z ω i j) := by
    intro i
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => v.ord (entries z ω i j))
      ⟨i,mem_univ _⟩
    exact ⟨j,fun k => hj k (mem_univ _)⟩
  choose pick hp using best
  have e1 : ∀ i u, -dx z a (ω (left u)) + dx z a (ω (row i)) =
      (z (ω (row i))).1 - (z (ω (left u))).1 := by
    intros; unfold dx; ring
  have e2 : ∀ i u, -dy z b (ω (right u)) + dy z b (ω (row i)) =
      (z (ω (row i))).2 - (z (ω (right u))).2 := by
    intros; unfold dy; ring
  have hn : ∀ i j, entries z ω i j ≠ 0 := fun i j =>
    mul_ne_zero (denominators sep inj i j.1).1 (denominators sep inj i j.2).2
  let s : Sample v D := {
    r := fun i => entries z ω i (pick i)
    x := fun i => dx z a (ω (row i))
    y := fun i => dy z b (ω (row i))
    a := fun u => -dx z a (ω (left u))
    b := fun u => -dy z b (ω (right u))
    rn := fun _ => hn _ _
    xn := by intro i u; rw [e1]; exact (denominators sep inj _ _).1
    yn := by intro i u; rw [e2]; exact (denominators sep inj _ _).2
    budget := by
      intro i j
      rw [e1,e2,← v.mul (denominators sep inj i j.1).1 (denominators sep inj i j.2).2]
      exact hp _ _
  }
  refine ⟨s,pick,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,?_,fun _ => rfl⟩
  ext i j
  simp only [s,Sample.base,cauchy,Matrix.of_apply,one_mul,e1,e2]
  rfl

omit [Fintype X] in
theorem summed_credit {z : X → Pt K} (sep : separated z) {ω : Slots D → X}
    (inj : Function.Injective ω) (nonzero : (global z ω).det ≠ 0)
    (S : Finset P) (v : P → LocalOrder K) (a b : P → K) (t : P → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (δ : ℝ) (R : (Slots D → X) → Prop)
    (balance : (∑ p ∈ S, (v p).ord (global z ω).det) ≤ 0) :
    ∃ pick : P → D × D → D × D,
      (∑ p ∈ S, credit (v p) (dx z (a p)) (dy z (b p)) c (t p) δ R ω) ≤
      ∑ i, ∑ p ∈ S, c * ((v p).ord (entries z ω i (pick p i)) : ℝ) := by
  choose s pick hm hb hr using fun p => realize (v p) sep inj (a p) (b p)
  have nd : ∀ p, (s p).base.det ≠ 0 := fun p => by rw [hb]; exact nonzero
  refine ⟨pick,?_⟩
  have h : ∀ p, credit (v p) (dx z (a p)) (dy z (b p)) c (t p) δ R ω ≤
      c * ((v p).ord (s p).matrix.det:ℝ) := by
    intro p
    unfold credit amount Law.yes
    split
    · next ok => rw [mul_one]; exact mul_le_mul_of_nonneg_left (ok.2 _ (hm p) (nd p)) hc
    · rw [mul_zero]
      exact mul_nonneg hc (by exact_mod_cast (s p).nonnegative (nd p))
  apply (sum_le_sum (s:=S) (fun p _ => h p)).trans
  simp only [(s _).order (nd _),hb,hr,Int.cast_add,Int.cast_sum,mul_add,mul_sum]
  rw [sum_add_distrib,sum_comm]
  apply add_le_of_nonpos_right
  rw [← mul_sum,← Int.cast_sum]
  exact mul_nonpos_of_nonneg_of_nonpos hc (by exact_mod_cast balance)

/- If all coordinate differences have order zero outside S, then so do
the Cauchy entries. The determinant can acquire zeros outside S. Thus
only a one-sided product formula on S is justified. -/
omit [Fintype X] in
theorem outside {z : X → Pt K} (sep : separated z) {ω : Slots D → X}
    (inj : Function.Injective ω) (nonzero : (global z ω).det ≠ 0)
    (v : LocalOrder K)
    (unit : ∀ i j, i ≠ j → v.ord ((z i).1-(z j).1) = 0 ∧ v.ord ((z i).2-(z j).2) = 0) :
    0 ≤ v.ord (global z ω).det := by
  have h : v.filter.high 0 (global z ω).det := by
    rw [det_apply']
    apply v.filter.sum
    intro σ _
    apply v.filter.signed
    have a : ∀ i j, v.filter.high 0 (global z ω i j) := by
      intro i j
      have hx := (denominators sep inj i j.1).1
      have hy := (denominators sep inj i j.2).2
      have ux := (unit (ω (row i)) (ω (left j.1)) (fun eq => by cases inj eq)).1
      have uy := (unit (ω (row i)) (ω (right j.2)) (fun eq => by cases inj eq)).2
      right
      change 0 ≤ (v.ord (((z (ω (row i))).1 - (z (ω (left j.1))).1)⁻¹ *
        ((z (ω (row i))).2 - (z (ω (right j.2))).2)⁻¹) : ℝ)
      rw [v.mul (inv_ne_zero hx) (inv_ne_zero hy),v.inv hx,v.inv hy,ux,uy]
      simp
    have hm := v.filter.prod univ (fun j => global z ω (σ j) j) (fun _ _ => a _ _)
    rwa [mul_zero] at hm
  exact_mod_cast (show (0:ℝ) ≤ (v.ord (global z ω).det:ℝ) from h.resolve_left nonzero)

def Formula (S : Finset P) (v : P → LocalOrder K) : Prop :=
  ∀ x : K, x ≠ 0 → (∀ p ∉ S, 0 ≤ (v p).ord x) → ∑ p ∈ S, (v p).ord x ≤ 0

def RowBound (D : Type) [Fintype D] (S : Finset P) (v : P → LocalOrder K)
    (z : X → Pt K) (c W : ℝ) (J : X → X → ℝ) : Prop :=
  ∀ (i : X) (a b : D → X), (∀ u, i ≠ a u) → (∀ u, i ≠ b u) →
  ∀ (u w : P → D),
    (∑ p ∈ S, c * ((v p).ord (((z i).1-(z (a (u p))).1) * ((z i).2-(z (b (w p))).2)) : ℝ)) ≤
      W + (∑ j, J i (a j)) + (∑ j, J i (b j))

omit [Fintype X] in
theorem bill {z : X → Pt K} (sep : separated z) {ω : Slots D → X}
    (inj : Function.Injective ω) (nonzero : (global z ω).det ≠ 0)
    (S : Finset P) (v : P → LocalOrder K) (a b : P → K) (t : P → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (δ : ℝ) (R : (Slots D → X) → Prop)
    (formula : Formula S v) (unit : ∀ p ∉ S, ∀ i j, i ≠ j →
      (v p).ord ((z i).1-(z j).1) = 0 ∧ (v p).ord ((z i).2-(z j).2) = 0)
    {W : ℝ} {J : X → X → ℝ} (hrow : RowBound D S v z c W J) :
    (∑ p ∈ S, credit (v p) (dx z (a p)) (dy z (b p)) c (t p) δ R ω) ≤ pairBill W J ω := by
  have balance := formula _ nonzero (fun p hp => outside sep inj nonzero (v p) (unit p hp))
  obtain ⟨pick,hpick⟩ := summed_credit sep inj nonzero S v a b t hc δ R balance
  apply hpick.trans
  apply sum_le_sum
  intro i _
  exact hrow (ω (row i)) (fun u => ω (left u)) (fun u => ω (right u))
    (fun _ eq => by cases inj eq) (fun _ eq => by cases inj eq)
    (fun p => (pick p i).1) (fun p => (pick p i).2)

variable {F : Type} [Field F] {A : Subring K}

omit [Fintype X] in
theorem separated.lift {ev : A →+* F} {z : X → Pt A} (h : separated (evalPts ev z)) :
    separated (liftPts A z) :=
  ⟨fun {_ _} e => h.1 (congrArg ev (A.subtype_injective e)),
   fun {_ _} e => h.2 (congrArg ev (A.subtype_injective e))⟩

/-- Equation (14), finite-set form. The role sparsity is used at the
actual physical specialization. The constant in the second term does
not grow with the sample dimension after dividing by d^3. -/
theorem weighted (μ : Law X) {m : ℝ} (small : ∀ x, μ.wt x ≤ m)
    (ev : A →+* F) (z : X → Pt A) (sep : separated (evalPts ev z))
    {n : ℕ} (thin : ∀ G, UnitCircleNetwork.T4.Plane (degree D) G → (∃ p, G p ≠ 0) →
      UnitCircleNetwork.AtMost (fun i => G (evalPts ev z i)=0) n)
    (sparse : ((Fintype.card D:ℝ)^2 + 2*Fintype.card D)^2*m + (Fintype.card D:ℝ)^2*n*m ≤ 1/4)
    {c δ : ℝ} (hc : 0 ≤ c) (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D) (large : 32 ≤ δ*Fintype.card D)
    (S : Finset P) (v : P → LocalOrder K) (a b : P → K) (t : P → ℝ)
    (ht : ∀ p ∈ S, 0 ≤ t p)
    (witness : ∀ p ∈ S, 0 < t p → ∃ α β,
      gap μ (v p) (dx (liftPts A z) (a p)) (dy (liftPts A z) (b p)) α β (t p) δ)
    (formula : Formula S v) (unit : ∀ p ∉ S, ∀ i j, i ≠ j →
      (v p).ord ((liftPts A z i).1-(liftPts A z j).1) = 0 ∧
      (v p).ord ((liftPts A z i).2-(liftPts A z j).2) = 0)
    {W : ℝ} {J : X → X → ℝ} (hW : 0 ≤ W) (hJ : ∀ i j, 0 ≤ J i j)
    (hrow : RowBound D S v (liftPts A z) c W J) :
    c*δ^2*(Fintype.card D:ℝ)^3*(∑ p ∈ S, t p)/256 ≤
      (Fintype.card D:ℝ)^2 * W + 2*(Fintype.card D:ℝ)^3*m^2*(∑ i, ∑ j, J i j) := by
  let R := regular (D:=D) (evalPts ev z)
  have fail := (failure μ _ sep small thin).trans sparse
  exact finite_bound μ small hc pos size large R fail S v _ _ t ht witness hW hJ
    (fun _ h => bill sep.lift h.1 (h.nonzero sep) S v a b t hc δ R formula unit hrow)

end
end Erdos104.Sampling

/-! Mixed entries integrate with one row label and two varying anchors.
On an omitted layer, pairwise agreement of unflagged vertices in at
least one axis is enough; no extra choice of principal axis is needed. -/

namespace Erdos104.Sampling
open Finset Erdos104Valuation
open scoped Classical
noncomputable section

section Mixed
variable {Λ V D : Type} [Fintype Λ] [DecidableEq V] [Fintype D]

def mixed (A B : Λ → V → V) (t : Λ) (i j k : V) : ℝ :=
  (if A t i = A t j then 1 else 0) + (if B t i = B t k then 1 else 0) - 1

def charge (A B : Λ → V → V) (I : Λ → V → ℝ) (t : Λ) (i j : V) : ℝ :=
  matchScore A B t i j + I t i + I t j

structure Flags (A B : Λ → V → V) (I : Λ → V → ℝ) : Prop where
  binary : ∀ t i, 1 ≤ I t i ∨ I t i = 0
  align : ∀ t i j, I t i = 0 → I t j = 0 → A t i = A t j ∨ B t i = B t j

variable {A B : Λ → V → V} {I : Λ → V → ℝ}

omit [Fintype Λ] [DecidableEq V] in
theorem Flags.nn (h : Flags A B I) (t i) : 0 ≤ I t i := by
  rcases h.binary t i with h|h <;> linarith only [h]

omit [Fintype Λ] in
theorem Flags.charge (h : Flags A B I) (t i j) : 0 ≤ charge A B I t i j := by
  unfold Sampling.charge matchScore
  rcases h.binary t i with hi | hi
  · split <;> split <;> linarith only [hi,h.nn t j]
  rcases h.binary t j with hj | hj
  · split <;> split <;> linarith only [hj,h.nn t i]
  rcases h.align t i j hi hj with e | e
  · rw [if_pos e]
    split <;> linarith only [hi,hj]
  · rw [if_pos e]
    split <;> linarith only [hi,hj]

omit [Fintype Λ] in
theorem Flags.covers (h : Flags A B I) (t i j k) :
    mixed A B t i j k ≤ Sampling.charge A B I t i j + Sampling.charge A B I t i k := by
  have nn := add_nonneg (h.charge t i j) (h.charge t i k)
  by_cases a : A t i = A t j
  · by_cases b : B t i = B t k
    · unfold mixed Sampling.charge matchScore
      rw [if_pos a,if_pos b]
      rcases h.binary t j with hj|hj
      · split <;> split <;> linarith only [hj,h.nn t i,h.nn t k]
      rcases h.binary t k with hk|hk
      · split <;> split <;> linarith only [hk,h.nn t i,h.nn t j]
      rcases h.align t j k hj hk with e|e
      · rw [if_pos (a.trans e)]
        split <;> linarith only [hj,hk,h.nn t i]
      · rw [if_pos (b.trans e.symm)]
        split <;> linarith only [hj,hk,h.nn t i]
    · simpa [mixed,a,b] using nn
  · unfold mixed
    rw [if_neg a]
    split <;> linarith only [nn]

def kept (cut : Λ → Bool) (c : ℝ) (t : Λ) := if cut t then c else 0
def skipped (cut : Λ → Bool) (c : ℝ) (t : Λ) := if cut t then 0 else c

theorem Flags.mixed_sum (h : Flags A B I) (cut : Λ → Bool) {c : ℝ} (hc : 0 ≤ c)
    (i : V) (a b : D → V) (u w : Λ → D) :
    (∑ t, c * mixed A B t i (a (u t)) (b (w t))) ≤
      (∑ t, kept cut c t) + (∑ j, omission (skipped cut c) A B I (i,a j)) +
        ∑ j, omission (skipped cut c) A B I (i,b j) := by
  unfold omission
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j t =>
      skipped cut c t * (matchScore A B t i (a j) + I t i + I t (a j))),
    sum_comm (s:=univ) (t:=univ) (f:=fun j t =>
      skipped cut c t * (matchScore A B t i (b j) + I t i + I t (b j))),
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases ht : cut t
  · simp only [kept,skipped,ht,if_true,zero_mul,sum_const_zero,add_zero]
    apply mul_le_of_le_one_right hc
    unfold mixed
    split <;> split <;> norm_num
  · simp [kept,skipped,ht]
    have pay (z : D → V) (j : D) :
        c * Sampling.charge A B I t i (z j) ≤ ∑ k, c*Sampling.charge A B I t i (z k) :=
      single_le_sum (f:=fun k => c*Sampling.charge A B I t i (z k))
        (fun k _ => mul_nonneg hc (h.charge t i (z k))) (mem_univ j)
    have e := mul_le_mul_of_nonneg_left (h.covers t i (a (u t)) (b (w t))) hc
    rw [mul_add] at e
    exact e.trans (add_le_add (pay a (u t)) (pay b (w t)))

end Mixed

section Pairs
variable {X V Λ : Type} [Fintype X] [DecidableEq V] [Fintype Λ]
variable {A B : Λ → V → V} {I : Λ → V → ℝ}

def pairFee (e : X → V) (wR : Λ → ℝ) (A B : Λ → V → V) (I : Λ → V → ℝ)
    (i j : X) := if i = j then 0 else omission wR A B I (e i,e j)

theorem Flags.nonnegative (h : Flags A B I) {wR : Λ → ℝ} (hw : ∀ t, 0 ≤ wR t)
    (ij : V × V) : 0 ≤ omission wR A B I ij :=
  sum_nonneg fun t _ => mul_nonneg (hw t) (h.charge t _ _)

omit [Fintype X] in
theorem Flags.fee_nn (h : Flags A B I) (e : X → V) {wR : Λ → ℝ} (hw : ∀ t, 0 ≤ wR t)
    (i j : X) : 0 ≤ pairFee e wR A B I i j := by
  unfold pairFee
  split
  · exact le_rfl
  · exact h.nonnegative hw _

theorem Flags.offdiag (h : Flags A B I) (e : X → V) (he : Function.Injective e)
    (W : Finset V) (mem : ∀ x, e x ∈ W)
    {wR : Λ → ℝ} (hw : ∀ t, 0 ≤ wR t) :
    (∑ i, ∑ j, pairFee e wR A B I i j) ≤
    ∑ ij ∈ (W ×ˢ W).filter (fun ij => ij.1 ≠ ij.2), omission wR A B I ij := by
  let L := (univ : Finset (X × X)).filter fun ij => ij.1 ≠ ij.2
  let q := fun ij : X × X => (e ij.1,e ij.2)
  have sub : L.image q ⊆ (W ×ˢ W).filter (fun ij => ij.1 ≠ ij.2) := by
    intro ij hij
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hij
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem _,mem _⟩,
      fun eq => (mem_filter.mp hp).2 (he eq)⟩
  have inj : Function.Injective q := fun _ _ eq =>
    Prod.ext (he (congrArg Prod.fst eq)) (he (congrArg Prod.snd eq))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun ij _ _ => h.nonnegative hw ij))
  rw [sum_image inj.injOn]
  unfold L
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [pairFee,q,ne_eq,ite_not]
  exact le_rfl

end Pairs

section Places
variable {P V K : Type} [DecidableEq V] [AddCommGroup K]

def axisA (S : Finset P) (lo hi m : P → ℤ)
    (val : ValuationFamily P K) (f : V → K) (t : ↥(cells S lo hi)) :=
  placeName val f (fun u => m u.1+u.2) t

def axisB (S : Finset P) (lo hi m : P → ℤ)
    (val : ValuationFamily P K) (g : V → K) (t : ↥(cells S lo hi)) :=
  placeName val g (fun u => -m u.1-u.2-1) t

theorem mixed_identity (S : Finset P) (lo hi m : P → ℤ)
    (val : ValuationFamily P K) (f g : V → K) (i : V) (a b : P → V) (x y : P → ℤ)
    (hx : ∀ p ∈ S, val.value p (f i-f (a p)) = x p)
    (hy : ∀ p ∈ S, val.value p (g i-g (b p)) = y p)
    (hxlo : ∀ p ∈ S, lo p ≤ x p-m p)
    (hylo : ∀ p ∈ S, lo p ≤ -(y p+m p))
    (hxhi : ∀ p ∈ S, x p-m p ≤ hi p)
    (hyhi : ∀ p ∈ S, -(y p+m p) ≤ hi p) (c : ℝ) :
    (∑ p ∈ S, c * ((x p+y p:ℤ):ℝ)) =
      ∑ t, c * mixed (axisA S lo hi m val f) (axisB S lo hi m val g) t i
        (a t.val.1) (b t.val.1) := by
  let M := fun t : Σ _ : P, ℤ =>
    mixed (placeName val f (fun u => m u.1+u.2))
      (placeName val g (fun u => -m u.1-u.2-1)) t i (a t.1) (b t.1)
  change _ = ∑ t : ↥(cells S lo hi), c * M t.val
  rw [sum_coe_sort _ (fun t => c * M t),cells,sum_sigma]
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum]
  apply congrArg (c * ·)
  have eq : (x p+y p) = ∑ j ∈ Ico (lo p) (hi p), score (x p-m p) (y p+m p) j := by
    rw [Erdos104Valuation.mass _ _ _ _ (hxlo p hp) (hylo p hp) (hxhi p hp) (hyhi p hp)]
    ring
  rw [eq,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  have e1 : (placeName val f (fun u => m u.1+u.2) ⟨p,j⟩ i =
      placeName val f (fun u => m u.1+u.2) ⟨p,j⟩ (a p)) ↔ j < x p-m p := by
    unfold placeName
    rw [valName_eq,hx p hp,WithTop.coe_lt_coe]
    dsimp only
    omega
  have e2 : (placeName val g (fun u => -m u.1-u.2-1) ⟨p,j⟩ i =
      placeName val g (fun u => -m u.1-u.2-1) ⟨p,j⟩ (b p)) ↔ -(y p+m p) ≤ j := by
    unfold placeName
    rw [valName_eq,hy p hp,WithTop.coe_lt_coe]
    dsimp only
    omega
  simp only [M,mixed,e1,e2,score,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_ite,Int.cast_zero]

end Places

end
end Erdos104.Sampling

/-! Adapter to the same principal valuation family and canonical labels
used for M3 and the G2 Gram estimates. -/

namespace Erdos104.Sampling
open Finset Erdos104Valuation OrderDet UnitCircleNetwork.Chords CapVal101 CapScaleVal101 WithZero
open scoped Classical
noncomputable section

variable {K X V D P : Type} [Field K] [DecidableEq V]

def orders (W : P → Valuation K ℤᵐ⁰) (p : P) : LocalOrder K where
  ord := (place (W p)).ord
  mul := fun {x y} => (place (W p)).prod x y
  add := by
    intro x y _ _ h
    let w := place (W p)
    have hm : At w (x+y) (min (w.ord x) (w.ord y)) :=
      (show At w x _ from Or.inr (min_le_left _ _)).add
        (show At w y _ from Or.inr (min_le_right _ _))
    exact hm.resolve_left h

theorem principal_formula (W : P → Valuation K ℤᵐ⁰) (pr : Principal W) (S : Finset P) :
    Formula S (orders W) := by
  intro x hx h
  have H := good_total (pr.outside hx) (pr.total hx) (subset_union_right (s₁:=S))
  apply le_trans _ H.le
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ hp => h p hp

omit [DecidableEq V] in
theorem off_support (W : P → Valuation K ℤᵐ⁰) (pr : Principal W) (L : Finset V) (f g : V → K)
    (e : X → V) (mem : ∀ i, e i ∈ L)
    (sep : separated (fun i => (f (e i),g (e i)))) :
    ∀ p ∉ commonSupport W pr L f g, ∀ i j, i ≠ j →
      (orders W p).ord (f (e i) - f (e j)) = 0 ∧
      (orders W p).ord (g (e i) - g (e j)) = 0 := by
  intro p hp i j ne
  have h1 : f (e i) - f (e j) ≠ 0 := sub_ne_zero.mpr fun eq => ne (sep.1 eq)
  have h2 : g (e i) - g (e j) ≠ 0 := sub_ne_zero.mpr fun eq => ne (sep.2 eq)
  exact ⟨(ord_zero_iff _ h1).mpr (pr.outside h1 p fun q =>
    hp (commonSupport_left W pr L f g (mem i) (mem j) q)),
    (ord_zero_iff _ h2).mpr (pr.outside h2 p fun q =>
      hp (commonSupport_right W pr L f g (mem i) (mem j) q))⟩

theorem row_bound [Fintype D] (W : P → Valuation K ℤᵐ⁰)
    (L : Finset V) (f g : V → K) (e : X → V) (mem : ∀ i, e i ∈ L)
    (sep : separated (fun i => (f (e i),g (e i))))
    (S : Finset P) (m : P → ℤ) {c : ℝ} (hc : 0 ≤ c) :
    let hi := radius W L f g m
    let lo := fun p => -hi p
    let A := axisA S lo hi m (toFamily W) f
    let B := axisB S lo hi m (toFamily W) g
    ∀ (cut : ↥(cells S lo hi) → Bool) (I : ↥(cells S lo hi) → V → ℝ),
      Flags A B I → RowBound D S (orders W) (fun i => (f (e i),g (e i))) c
        (∑ t, kept cut c t) (pairFee e (skipped cut c) A B I) := by
  intro hi lo A B cut I h i a b ha hb u w
  let x := fun p => (place (W p)).ord (f (e i) - f (e (a (u p))))
  let y := fun p => (place (W p)).ord (g (e i) - g (e (b (w p))))
  have h1 : ∀ j, f (e i) - f (e (a j)) ≠ 0 := fun j =>
    sub_ne_zero.mpr fun eq => ha j (sep.1 eq)
  have h2 : ∀ j, g (e i) - g (e (b j)) ≠ 0 := fun j =>
    sub_ne_zero.mpr fun eq => hb j (sep.2 eq)
  have H := mixed_identity S lo hi m (toFamily W) f g (e i)
    (fun p => e (a (u p))) (fun p => e (b (w p))) x y
    (fun p _ => family_at_nonzero W p (h1 _)) (fun p _ => family_at_nonzero W p (h2 _))
    (fun p _ => (radius_bounds W L f g m p (mem i) (mem _)).1)
    (fun p _ => (radius_bounds W L f g m p (mem i) (mem _)).2.1)
    (fun p _ => (radius_bounds W L f g m p (mem i) (mem _)).2.2.1)
    (fun p _ => (radius_bounds W L f g m p (mem i) (mem _)).2.2.2) c
  have hit := H.le.trans (h.mixed_sum cut hc (e i) (e ∘ a) (e ∘ b)
    (fun t => u t.val.1) (fun t => w t.val.1))
  simpa only [pairFee,if_neg (ha _),if_neg (hb _),Function.comp_apply,x,y,orders,
    Place.prod _ _ _ (h1 _) (h2 _)] using hit

end
end Erdos104.Sampling

namespace Erdos104.Sampling
open Finset Erdos104Valuation OrderDet UnitCircleNetwork.Chords CapVal101 CapScaleVal101 WithZero
open scoped Classical
noncomputable section

variable {K X V D P F : Type} [Field K] [DecidableEq V] [Field F]
    [Fintype X] [Fintype D] [DecidableEq D] {A : Subring K}

/-- Principal-place version of G3's finite inequality. The full finite
label set L (including centers if desired) can exceed the G2 vertex set U;
only the sampled role must inject into U. The right side uses exactly the
off-diagonal ordered-pair sum of place_gram_m3. -/
theorem principal_weighted (μ : Law X) {M : ℝ} (small : ∀ i, μ.wt i ≤ M)
    (ev : A →+* F) (z : X → Pt A) (sep : separated (evalPts ev z))
    {n : ℕ} (thin : ∀ G, UnitCircleNetwork.T4.Plane (degree D) G → (∃ p, G p ≠ 0) →
      UnitCircleNetwork.AtMost (fun i => G (evalPts ev z i)=0) n)
    (sparse : ((Fintype.card D:ℝ)^2 + 2*Fintype.card D)^2*M + (Fintype.card D:ℝ)^2*n*M ≤ 1/4)
    {c δ : ℝ} (hc : 0 ≤ c) (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D) (large : 32 ≤ δ*Fintype.card D)
    (W : P → Valuation K ℤᵐ⁰) (pr : Principal W)
    (L U : Finset V) (f g : V → K) (e : X → V) (inj : Function.Injective e)
    (mem : ∀ i, e i ∈ L) (role : ∀ i, e i ∈ U)
    (agree : liftPts A z = fun i => (f (e i),g (e i)))
    (m : P → ℤ) (a b : P → K) (t : P → ℝ) :
    let S := commonSupport W pr L f g
    let hi := radius W L f g m
    let lo := fun p => -hi p
    let C := axisA S lo hi m (toFamily W) f
    let E := axisB S lo hi m (toFamily W) g
    ∀ (cut : ↥(cells S lo hi) → Bool) (I : ↥(cells S lo hi) → V → ℝ),
      Flags C E I →
      (∀ p ∈ S, 0 ≤ t p) →
      (∀ p ∈ S, 0 < t p → ∃ α β, gap μ (orders W p) (fun i => f (e i)-a p)
        (fun i => g (e i)-b p) α β (t p) δ) →
      c*δ^2*(Fintype.card D:ℝ)^3*(∑ p ∈ S, t p)/256 ≤
        (Fintype.card D:ℝ)^2 * (∑ l, kept cut c l) +
          2*(Fintype.card D:ℝ)^3*M^2*
          (∑ ij ∈ (U ×ˢ U).filter (fun ij => ij.1 ≠ ij.2),
            omission (skipped cut c) C E I ij) := by
  intro S hi lo C E cut I h ht hg
  have hsep := sep.lift
  rw [agree] at hsep
  have hu := off_support W pr L f g e mem hsep
  have hrow := row_bound (D:=D) W L f g e mem hsep S m hc cut I h
  have hU : 0 ≤ ∑ l, kept cut c l := by
    apply sum_nonneg
    intro l _
    unfold kept
    split <;> first | exact hc | exact le_rfl
  have hR : ∀ l, 0 ≤ skipped cut c l := by
    intro l
    unfold skipped
    split <;> first | exact hc | exact le_rfl
  have hJ := h.fee_nn e hR
  have bound := weighted μ small ev z sep thin sparse hc pos size large S (orders W) a b t ht
    (by rw [agree]; exact hg) (principal_formula W pr S) (by rw [agree]; exact hu)
    hU hJ (by rw [agree]; exact hrow)
  exact bound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (h.offdiag e inj U role hR) (by positivity)) _)

end
end Erdos104.Sampling
