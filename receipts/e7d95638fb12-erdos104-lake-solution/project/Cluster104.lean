import Fixed104
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! A quantitative finite amplification of the ordered triangle estimate.
All powers and the chosen moment k use natural exponents; no logarithm,
limiting argument, or independence of the triangle table is required. -/

namespace Erdos104.Amplify
open Finset

/-- Denominator for the heavy-pair threshold. -/
noncomputable def scale (j : ℕ) (b : ℝ) := (b ^ (64*j)) ^ 2

theorem moment {q n : ℝ} (hq : 1 < q) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ q^k ∧ q^k ≤ q*n := by
  have ex : ∃ k : ℕ, n ≤ q^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n hq
    exact ⟨k,hk.le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  have hq0 := (zero_lt_one.trans hq).le
  cases he : Nat.find ex with
  | zero =>
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le hq.le hn
  | succ k =>
    have hh := Nat.find_min ex (m:=k) (by omega)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) hq0

theorem light {q n l : ℝ} {k : ℕ} (hq : 0 < q) (hl : 0 ≤ l) (hln : l ≤ n)
    (hk : n ≤ q^k) : l^2 * (q⁻¹ ^ k)^2 ≤ 1 := by
  rw [← mul_pow,inv_pow, ← div_eq_mul_inv]
  exact pow_le_one₀ (div_nonneg hl (pow_pos hq _).le)
    ((div_le_one (pow_pos hq _)).mpr (hln.trans hk))

theorem scale_gt {b : ℝ} {j : ℕ} (hb : 1 < b) (hj : 1 ≤ j) : 1 < scale j b :=
  one_lt_pow₀ (one_lt_pow₀ hb (n:=64*j) (by omega)) (by decide)

private theorem compare {b a R n : ℝ} (hb : 1 < b)
    (density : n^2 ≤ a*R) (k : ℕ) :
    n^128 ≤ (a*b^k)^64 * (R * (b⁻¹)^k)^64 := by
  have h := pow_le_pow_left₀ (sq_nonneg n) density 64
  have eq : a*b^k * (R*(b⁻¹)^k) = a*R := by
    have hb' : b ≠ 0 := (zero_lt_one.trans hb).ne'
    rw [inv_pow]
    field_simp
  rw [← mul_pow,eq]
  simpa only [← pow_mul] using h

private theorem combine {a b R n m h l A : ℝ} {j k : ℕ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 1 < b)
    (hd : n^2 ≤ a*R)
    (hh : 0 ≤ h) (heavy : h ≤ A*n) (hl : 0 ≤ l) (hln : l ≤ n)
    (hq : 1 < scale j b) (hk : n ≤ (scale j b)^k)
    (test : (R * (b⁻¹)^k)^64 ≤
      n^112 * (n^5*m + 54*n^7) * (h + l^2 * ((scale j b)⁻¹^k)^2)^8) :
    n^3 ≤ (55 * (A+1)^8 * a^64) * (b^k)^64 * max m (n^2) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hi := light (zero_lt_one.trans hq) hl hln hk
  have hl' : h + l^2 * ((scale j b)⁻¹^k)^2 ≤ (A+1)*n := by
    linarith only [heavy,hi,hn]
  have hu : n^5*m + 54*n^7 ≤ n^5 * (55*max m (n^2)) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left m (n^2)) (pow_pos hn' 5).le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right m (n^2)) (pow_pos hn' 5).le
    linarith only [h1,h2]
  have hx := pow_le_pow_left₀ (add_nonneg hh (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hl' 8
  have htop := mul_le_mul
    (mul_le_mul_of_nonneg_left hu (pow_pos hn' 112).le)
    hx (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hn' 125)
  calc
    n^125 * n^3 = n^128 := by ring
    _ ≤ _ := compare hb hd k
    _ ≤ _ := mul_le_mul_of_nonneg_left (test.trans htop)
      (pow_nonneg (mul_nonneg ha (pow_pos (zero_lt_one.trans hb) k).le) 64)
    _ = _ := by
      generalize A+1 = u
      generalize max m (n^2) = t
      ring

private theorem extend {j : ℕ} {n m M : ℝ} (hj : 1 ≤ j)
    (hn : 1 ≤ n) (hM : 0 ≤ M)
    (gap : m^j * n ≤ M * (n^3)^j) :
    (max m (n^2))^j * n ≤ (M+1) * (n^3)^j := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  rcases le_total (n^2) m with h|h
  · rw [max_eq_left h]
    exact gap.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity))
  · rw [max_eq_right h]
    calc
      _ ≤ (n^2)^j * n^j :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by omega)) (by positivity)
      _ = (n^3)^j := by rw [← mul_pow]; ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hM)

private theorem cancelPower {j k : ℕ} {n b x M C : ℝ}
    (hn : 1 ≤ n) (hb : 1 < b) (hC : 0 ≤ C)
    (gap : x^j * n ≤ M * (n^3)^j)
    (loss : n^3 ≤ C * (b^k)^64 * x)
    (hk : (scale j b)^k ≤ scale j b * n) :
    n ≤ (M*C^j)^2 * scale j b := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hb' : 0 < b := zero_lt_one.trans hb
  have hp : n ≤ (M*C^j) * ((b^(64*j))^k) := by
    apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hn' 3) j)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pow_pos hn' 3).le loss j) hn'.le
      _ = (C * (b^k)^64)^j * (x^j * n) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left gap (pow_nonneg
        (mul_nonneg hC (pow_pos (pow_pos hb' k) 64).le) j)
      _ = _ := by
        rw [mul_pow,← pow_mul (b^k) 64 j,← pow_mul b k (64*j),
          Nat.mul_comm k (64*j),pow_mul b (64*j) k]
        ring
  have hq := pow_le_pow_left₀ hn'.le hp 2
  rw [mul_pow,← pow_mul (b^(64*j)) k 2,Nat.mul_comm k 2,pow_mul (b^(64*j)) 2 k] at hq
  have hx' := hq.trans (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
  rw [sq,← mul_assoc] at hx'
  exact le_of_mul_le_mul_right hx' hn'

/-- Uniform finite cap on n whenever the table of large correlation has
density ≥ 1/a, threshold 1/b, and the number of heavy pairs is ≤ A·n. -/
theorem cap {j : ℕ} {a b R n M h l A : ℝ}
    (hj : 1 ≤ j) (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 1 < b) (hM : 0 ≤ M)
    (hd : n^2 ≤ a*R) (hh : 0 ≤ h) (heavy : h ≤ A*n) (hl : 0 ≤ l) (hln : l ≤ n)
    (all : ∀ k : ℕ, ∃ m : ℝ, m^j * n ≤ M * (n^3)^j ∧
      (R * (b⁻¹)^k)^64 ≤ n^112 * (n^5*m + 54*n^7) *
        (h + l^2 * ((scale j b)⁻¹^k)^2)^8) :
    n ≤ ((M+1)*(55 * (A+1)^8 * a^64)^j)^2 * scale j b := by
  have hq := scale_gt hb hj
  obtain ⟨k,hk,hu⟩ := moment hq hn
  obtain ⟨m,hm,test⟩ := all k
  have loss := combine hn ha hb hd hh heavy hl hln hq hk test
  have hgap := extend hj hn hM hm
  have ha8 : 0 ≤ (A+1)^8 := by rw [show 8 = 4*2 by decide,pow_mul]; exact sq_nonneg _
  have hc := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 55) ha8) (pow_nonneg ha 64)
  exact cancelPower hn hb hc hgap loss hu

/-- Cast only the natural input counts of `Spectral.actualHeavy`. -/
theorem capNat {j n R M h l : ℕ} {a b A : ℝ}
    (hj : 1 ≤ j) (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 1 < b)
    (hd : (n:ℝ)^2 ≤ a*R) (heavy : (h:ℝ) ≤ A*n) (hln : l ≤ n)
    (all : ∀ k : ℕ, ∃ m : ℕ, m^j * n ≤ M * (n^3)^j ∧
      ((R:ℝ) * (b⁻¹)^k)^64 ≤ (n:ℝ)^112 * ((n^5*m + 54*n^7 : ℕ) : ℝ) *
        ((h:ℝ) + (l:ℝ)^2 * ((scale j b)⁻¹^k)^2)^8) :
    (n:ℝ) ≤ (((M:ℝ)+1)*(55 * (A+1)^8 * a^64)^j)^2 * scale j b := by
  refine cap hj (by exact_mod_cast hn) ha hb (Nat.cast_nonneg M) hd
    (Nat.cast_nonneg h) heavy (Nat.cast_nonneg l) (Nat.cast_le.mpr hln) ?_
  intro k
  obtain ⟨m,hm,ht⟩ := all k
  refine ⟨m,by exact_mod_cast hm,?_⟩
  push_cast at ht
  exact ht

end Erdos104.Amplify

/-! A finite cluster bound for the actual scalar correlation. The hypothesis
is a bound on the image of an entire cluster, not pairwise preservation by
projection. All sums in this module are over the actual real weights. -/

namespace Erdos104.Cluster
open UnitCircleNetwork UnitCircleNetwork.Spectral Finset

variable {X I : Type} {B ρ ξ : ℝ}

private theorem sameSign (J : Finset X) (u : X → ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (gap : ξ < ρ^2)
    (sign : (∀ y ∈ J, ρ ≤ u y) ∨ (∀ y ∈ J, u y ≤ -ρ))
    (bound : (∑ y ∈ J, u y)^2 ≤ B * J.card + ξ * (J.card:ℝ)^2) :
    (J.card:ℝ) ≤ B/(ρ^2-ξ) := by
  obtain hj|hj := J.eq_empty_or_nonempty
  · simp only [hj,card_empty,Nat.cast_zero]
    exact div_nonneg hB (sub_nonneg.mpr gap.le)
  have pos : 0 < (J.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hj)
  have low : ((J.card:ℝ) * ρ)^2 ≤ (∑ y ∈ J, u y)^2 := by
    rcases sign with sign|sign
    · apply pow_le_pow_left₀ (mul_pos pos hρ).le
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum sign
    · have h : (∑ y ∈ J, u y) ≤ J.card * (-ρ) := by
        simpa only [sum_const,nsmul_eq_mul] using sum_le_sum sign
      rw [← neg_sq (∑ y ∈ J, u y)]
      apply pow_le_pow_left₀ (mul_pos pos hρ).le
      linarith only [h]
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  apply le_of_mul_le_mul_right _ pos
  linarith only [low,bound]

/-- One-sided control after an arbitrary common test, for each finite
cluster. It bounds the squared norm of a sum, not the sum of norms. -/
def Flat (V : Finset X) (E : Form ℝ I) (f : I → X → ℝ) (B ξ : ℝ) : Prop :=
  ∀ J ⊆ V, E.v (fun t => (∑ y ∈ J, f t y)^2) ≤
    B * J.card + ξ * (J.card:ℝ)^2

theorem eval_count [DecidableEq X] {l : List X} (hl : l.Nodup) (f : X → ℝ) :
    (Form.count l).v f = ∑ i ∈ l.toFinset, f i := by
  rw [List.sum_toFinset f hl]
  clear hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + (Form.count xs).v f = _
    simp only [ih,List.map_cons,List.sum_cons]

theorem flip_sum (E : Form ℝ I) (J : Finset X) (f : I → X → ℝ) :
    (∑ y ∈ J, E.v (fun t => f t y)) = E.v (fun t => ∑ y ∈ J, f t y) := by
  classical
  have h := E.flip (Form.count J.toList).toLinear f
  simp only [eval_count J.nodup_toList,toList_toFinset] at h
  exact h.symm

theorem row {V : Finset X} {E : Form ℝ I} {f : I → X → ℝ}
    (mass : E.mass = 1) (hf : ∀ t x, f t x ^ 2 ≤ 1) (flat : Flat V E f B ξ)
    (x : X) {J : Finset X} (hj : J ⊆ V) :
    (∑ y ∈ J, E.v fun t => f t x * f t y)^2 ≤ B * J.card + ξ * (J.card:ℝ)^2 := by
  rw [flip_sum E J (fun t y => f t x * f t y)]
  simp only [← mul_sum]
  have hcs := E.cs (fun t => f t x) (fun t => ∑ y ∈ J, f t y)
  have top : E.v (fun t => f t x ^ 2) ≤ 1 := by
    rw [← mass]
    exact E.mono (fun t => hf t x)
  have nn : 0 ≤ E.v (fun t => (∑ y ∈ J, f t y)^2) :=
    Linear.nn _ fun _ => sq_nonneg _
  exact (hcs.trans (mul_le_of_le_one_left nn top)).trans (flat _ hj)

/-- Heavy means strictly above ρ in absolute value, in either sign.
All pairs are counted in order, including the diagonal of the list. -/
theorem count [DecidableEq X] {l : List X} {E : Form ℝ I} {f : I → X → ℝ}
    (hl : l.Nodup) (mass : E.mass = 1) (hf : ∀ t x, f t x ^ 2 ≤ 1)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (gap : ξ < ρ^2)
    (flat : Flat l.toFinset E f B ξ) :
    (heavyCount l E f ρ : ℝ) ≤ (2*B/(ρ^2-ξ)) * l.length := by
  classical
  let P := fun p : X × X => ρ < absQ (E.v fun t => f t p.1 * f t p.2)
  change (selected (cart l l) P : ℝ) ≤ _
  rw [← count_flag, count_cart, Form.prod_v, eval_count hl]
  have calcRow (x : X) :
      (Form.count l).v (fun y => flag P (x,y)) ≤ 2*B/(ρ^2-ξ) := by
    let J := l.toFinset.filter fun y => P (x,y)
    let u := fun y => E.v (fun t => f t x * f t y)
    have eq : (Form.count l).v (fun y => flag P (x,y)) = (J.card : ℝ) := by
      rw [eval_count hl]
      unfold flag J
      rw [← sum_filter]
      simp
    let pos := fun y => 0 ≤ u y
    have hp : ((J.filter pos).card:ℝ) ≤ B/(ρ^2-ξ) := by
      apply sameSign _ u hB hρ gap (Or.inl ?_)
        (row mass hf flat x ((filter_subset _ J).trans (filter_subset _ _)))
      intro y hy
      obtain ⟨hy,hh⟩ := mem_filter.mp hy
      have ht : ρ < absQ (u y) := (mem_filter.mp hy).2
      rw [absQ,if_pos (show 0 ≤ u y from hh)] at ht
      exact ht.le
    have hm : ((J.filter fun y => ¬pos y).card:ℝ) ≤ B/(ρ^2-ξ) := by
      apply sameSign _ u hB hρ gap (Or.inr ?_)
        (row mass hf flat x ((filter_subset _ J).trans (filter_subset _ _)))
      intro y hy
      obtain ⟨hy,hh⟩ := mem_filter.mp hy
      have ht : ρ < absQ (u y) := (mem_filter.mp hy).2
      rw [absQ,if_neg (show ¬ 0 ≤ u y from hh)] at ht
      linarith only [ht]
    have sumj := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=J) pos)
    rw [eq,← sumj,Nat.cast_add, mul_div_assoc, two_mul]
    exact add_le_add hp hm
  calc
    _ ≤ ∑ _ ∈ l.toFinset, (2*B/(ρ^2-ξ)) := sum_le_sum (fun x _ => calcRow x)
    _ = _ := by rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup hl,mul_comm]

end Erdos104.Cluster

namespace Erdos104.Cluster
open UnitCircleNetwork UnitCircleNetwork.Spectral UnitCircleNetwork.T4.QE
open Erdos104.Amplify Finset

-- The Std prelude and Mathlib infer definitionally equal natural powers.
-- Compare their instances at variable exponents, never expanding 2^30 factors.
local notation "nativePow" => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem nativeGap {j m n M : ℕ}
    (h : nativePow m j * n ≤
       M * nativePow
         (nativePow n 3) j) :
    m^j * n ≤ M * (n^3)^j := h

/-- Exponent in the actual 3×3×3 network bound. -/
def power : ℕ := 2^21*(2*256)

/-- The heavy-pair threshold depends only on the target correlation. -/
noncomputable def threshold (b : ℝ) := (scale power b)⁻¹

theorem threshold_pos {b : ℝ} (hb : 1 < b) : 0 < threshold b :=
  inv_pos.mpr (zero_lt_one.trans (scale_gt hb (by decide : 1 ≤ power)))

/-- The real scalar large-correlation subrelation cannot have positive density
on a sufficiently large physical table satisfying the post-deletion cluster
bound. Constants are fixed before the table and before the test functions. -/
theorem sparse {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : Chords.RealSlice F} (closed : Chords.T3Fiber.Closed F) (big : Large F)
    (nonreal : ∃ z, ¬Grid.Real S z)
    {a b B ξ : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hB : 0 ≤ B)
    (gap : ξ < (threshold b)^2) :
    ∃ N : ℕ, ∀ {X Y Z I : Type} [DecidableEq X] {n : ℕ} {H K : X → Y → Z → Prop}
      {J : Chords.Realization F H}, Table J S n → N ≤ n →
      (∀ x y z, K x y z → H x y z) →
      ∀ (l : List X) (r : List Y) (s : List Z), l.Nodup → r.Nodup → s.Nodup →
      ∀ (T : List I) (w : I → ℝ) (hw : ∀ t, 0 ≤ w t), (Form.count T).v w = 1 →
      ∀ (f : I → X → ℝ) (g : I → Y → ℝ) (h : I → Z → ℝ),
      (∀ t x, f t x ^ 2 ≤ 1) → (∀ t y, g t y ^ 2 ≤ 1) → (∀ t z, h t z ^ 2 ≤ 1) →
      Flat l.toFinset ((Form.count T).weight w hw) f B ξ →
      (∀ x y z, K x y z →
        b⁻¹ ≤ absQ (agg ((Form.count T).weight w hw) f g h z y x)) →
      a * recordCount l r s K < (n:ℝ)^2 := by
  classical
  obtain ⟨D,M,all⟩ := actualHeavy (R:=ℝ) closed big nonreal
  let A := 2*B/((threshold b)^2-ξ)
  obtain ⟨d,hd⟩ := exists_nat_gt
    ((((M:ℝ)+1)*(55*(A+1)^8*a^64)^power)^2 * scale power b)
  refine ⟨max D d,?_⟩
  intro X Y Z I inst n H K J table hn sub l r s hl hr hs T w hw unit f g h hf hg hh flat high
  have hlN : l.length ≤ n := by
    obtain ⟨L⟩ := table.xs
    have q : AtMost (fun _ : X => True) n :=
      ⟨fun x => L.f x.val, fun _ _ e => Subtype.ext (L.inj e)⟩
    exact q.list l hl (fun _ _ => trivial)
  have hE := (Form.weight_mass (Form.count T) w hw).trans unit
  have hρ := threshold_pos hb
  have hcount := count hl hE hf hB hρ gap flat
  have hA : 0 ≤ A := div_nonneg (by positivity) (sub_nonneg.mpr gap.le)
  have heavy := hcount.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlN) hA)
  by_contra! density
  have bound := capNat
    (j:=nativePow 2 21 * (2*256)) (M:=M) (by decide) table.pos ha hb density heavy hlN
    (fun k => by
      obtain ⟨m,gm,test⟩ := all table ((le_max_left _ _).trans hn) sub k l r s hl hr hs T w hw unit
        f g h hf hg hh (threshold b) b⁻¹ (inv_nonneg.mpr (zero_lt_one.trans hb).le) high
      have gu := nativeGap gm
      exact ⟨m,gu,test⟩)
  exact (not_lt_of_ge bound) (hd.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))

end Erdos104.Cluster

namespace Erdos104.Cluster
open UnitCircleNetwork.Spectral Finset
variable {X I : Type} {V : Finset X} {E : Form ℝ I} {f : I → X → ℝ}

/-- It suffices to bound one Gram entry from above for each distinct pair
before the common test. The common test is controlled only on whole sums,
so no pairwise inequality through the test is assumed. -/
theorem flat_of_gram (G : X → X → ℝ) {L ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (diag : ∀ x ∈ V, G x x ≤ L)
    (off : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → G x y ≤ ε)
    (op : ∀ J ⊆ V, E.v (fun t => (∑ y ∈ J, f t y)^2) ≤
      C * ∑ x ∈ J, ∑ y ∈ J, G x y) :
    Flat V E f (C*L) (C*ε) := by
  classical
  intro J hj
  have h (x) (hx : x ∈ J) : ∑ y ∈ J, G x y ≤ L + J.card * ε := by
    calc
      _ ≤ ∑ y ∈ J, ((if x=y then L else 0)+ε) := by
        apply sum_le_sum
        intro y hy
        split
        · subst y
          exact (diag x (hj hx)).trans (le_add_of_nonneg_right hε)
        · rw [zero_add]
          exact off x (hj hx) y (hj hy) (by assumption)
      _ = _ := by
        rw [sum_add_distrib,sum_ite_eq_of_mem _ _ _ hx,sum_const,nsmul_eq_mul]
  have ht := (op J hj).trans (mul_le_mul_of_nonneg_left (sum_le_sum h) hC)
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans_eq (by ring)

end Erdos104.Cluster
