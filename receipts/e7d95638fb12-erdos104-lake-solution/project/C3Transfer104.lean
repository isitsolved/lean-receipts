import C3Coins104
import C3Gauge104

/-! Finite simultaneous sign test from endpoint norms.
The outer radius uses only an isometry, the inner one only finite Taylor data. -/

namespace Erdos104C3
open Finset Polynomial
noncomputable section

def flip (i : Sign) : Sign := (!i.1,!i.2.1,!i.2.2)

namespace Gauge

variable {R : Type*} [CommRing R] [Nontrivial R] {g : Gauge R}
    {B H L T A : ℝ}

omit [Nontrivial R] in
theorem sub (g : Gauge R) (x y : R) :
    g.v (x-y) ≤ max (g.v x) (g.v y) := by
  simpa only [sub_eq_add_neg,map_neg_eq_map] using g.ultra x (-y)

def clean (g : Gauge R) := ∀ m n : ℕ, m ≠ n → g.v ((m:R) - n) = 1

omit [Nontrivial R] in
theorem clean.nat (h : g.clean) (m : ℕ) : g.v (m:R) ≤ 1 := by
  by_cases n : m=0
  · simp [n]
  simpa using (h m 0 n).le

omit [Nontrivial R] in
theorem clean.poly (h : g.clean) (a : ℝ) : (g.poly a).clean := by
  intro m n e
  simpa only [Gauge.const,map_sub,map_natCast] using
    (g.const a ((m:R)-n)).trans (h m n e)

omit [Nontrivial R] in
theorem clean.one_bad (h : g.clean) (x y : R) (m n : ℕ)
    (bad : g.v (x+m*y) < max (g.v x) (g.v y))
    (bad' : g.v (x+n*y) < max (g.v x) (g.v y)) : m=n := by
  by_contra ne
  have small : g.v (x+m*y - (x+n*y)) < max (g.v x) (g.v y) :=
    (g.sub _ _).trans_lt (max_lt bad bad')
  rw [add_sub_add_left_eq_sub,←sub_mul,map_mul,h m n ne,one_mul] at small
  have u := g.sub (x+m*y) (m*y)
  rw [add_sub_cancel_right] at u
  have r : g.v (m*y) ≤ g.v y := by
    rw [map_mul]
    exact mul_le_of_le_one_left (g.v.nonneg _) (h.nat m)
  exact (max_lt (u.trans_lt (max_lt bad (r.trans_lt small))) small).false

omit [Nontrivial R] in
theorem clean.mix (h : g.clean) (f : Sign → R) :
    ∃ m : ℕ, ∀ i, g.v (f i + m * f (flip i)) = max (g.v (f i)) (g.v (f (flip i))) := by
  classical
  let b (i : Sign) := { m : ℕ | g.v (f i + m * f (flip i)) < max (g.v (f i)) (g.v (f (flip i))) }
  have hs : (⋃ i, b i).Finite := Set.finite_iUnion fun i =>
    Set.Subsingleton.finite (fun _ u _ v => h.one_bad _ _ _ _ u v)
  obtain ⟨m,hm⟩ := hs.exists_notMem
  refine ⟨m,fun i => le_antisymm ?_ (le_of_not_gt fun k => hm (Set.mem_iUnion.mpr ⟨i,k⟩))⟩
  apply (g.ultra _ _).trans
  apply max_le_max le_rfl
  rw [map_mul]
  exact mul_le_of_le_one_left (g.v.nonneg _) (h.nat m)

def debit (g : Gauge R) (B H : ℝ) (x : R) :=
  B - Real.log (max (Real.exp (B-H)) (g.v x))

omit [Nontrivial R] in
theorem max_value (g : Gauge R) (x : R) (le : T ≤ H) :
    max (Real.exp (-(T-B))) (g.v x) = Real.exp (B - min T (g.debit B H x)) := by
  have e (u v : ℝ) : B - min u v = max (B-u) (B-v) := by
    rcases le_total u v with l|l
    · rw [min_eq_left l,max_eq_left (sub_le_sub_left l B)]
    · rw [min_eq_right l,max_eq_right (sub_le_sub_left l B)]
  rw [debit,e, sub_sub_cancel,Real.exp_monotone.map_max,
      Real.exp_log (lt_max_of_lt_left (Real.exp_pos _)),neg_sub]
  rw [←max_assoc,max_eq_left (Real.exp_le_exp.mpr (sub_le_sub_left le B))]

def packet (f : Sign → R) := ∏ i, (X + C (f i))

theorem packet_value (g : Gauge R) (f : Sign → R) (le : T ≤ H) :
    (g.poly (T-B)).v (packet f) =
      Real.exp (8*B - ∑ i, min T (g.debit B H (f i))) := by
  unfold packet
  rw [map_prod]
  simp_rw [linear,g.max_value _ le]
  rw [← Real.exp_sum, sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have size : (Fintype.card Sign : ℝ) = 8 := by
    exact_mod_cast (by decide : Fintype.card Sign = 8)
  rw [size]

omit [Nontrivial R] in
theorem debit_mono {x y : R} (le : g.v x ≤ g.v y) :
    g.debit B H y ≤ g.debit B H x :=
  sub_le_sub_left (Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _))
    (max_le_max le_rfl le)) _

omit [Nontrivial R] in
theorem debit_paid {x : R} (h : g.high (H-B) x) : g.debit B H x = H := by
  unfold high at h
  rw [neg_sub] at h
  rw [debit,max_eq_left h, Real.log_exp, sub_sub_cancel]

omit [Nontrivial R] in
theorem debit_get {x : R} (h : T ≤ g.debit B H x) : g.high (T-B) x := by
  unfold debit at h
  have e : Real.log (max (Real.exp (B-H)) (g.v x)) ≤ B - T := by linarith
  have v := Real.exp_le_exp.mpr e
  rw [Real.exp_log (lt_max_of_lt_left (Real.exp_pos _))] at v
  rw [high,neg_sub]
  exact (le_max_right _ _).trans v

def mix (f : Sign → R) (m : ℕ) (i : Sign) := f i + m * f (flip i)

structure Annulus (g : Gauge R) (d A B H : ℝ) (P : ℕ → R[X][X])
    (f : Sign → R[X]) : Prop where
  base : ((g.poly 0).poly (-B)).high (-(8*B)) (P 0)
  outside : ∀ t, 0 < t → t ≤ H → ∀ m, ((g.poly A).poly (t-B)).v (P m) ≤
    ((g.poly A).poly (t-B)).v (P 0)
  inside : ∀ t, 0 < t → t ≤ H → ∀ m, ((g.poly (d*A)).poly (t-B)).v (P m) =
    ((g.poly (d*A)).poly (t-B)).v (packet (mix f m))

variable {P : ℕ → R[X][X]} {f : Sign → R[X]} {d : ℝ}

theorem Annulus.comparison (c : Annulus g d A B H P f) (ha : 0 ≤ A)
    (hd : 1 ≤ d) (t : ℝ) (ht : 0 < t) (le : d*t ≤ H) (m : ℕ) :
    ∑ i, min t ((g.poly (d*A)).debit B H (f i) / d) ≤
      ∑ i, min t ((g.poly (d*A)).debit B H (mix f m i)) := by
  have hl : t ≤ H := (le_mul_of_one_le_left ht.le hd).trans le
  have d0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let p := fun i => (g.poly (d*A)).debit B H (f i)
  let q := fun i => (g.poly (d*A)).debit B H (mix f m i)
  have b : ((g.poly (d*A)).poly (d*t-B)).high
      ((∑ i, min (d*t) (p i))-8*B) (P 0) := by
    rw [high,c.inside _ (by positivity) le,packet_value _ _ le,neg_sub]
    simp only [mix,p,Nat.cast_zero,zero_mul,add_zero,le_refl]
  have u := interpolate hd c.base b
  have y := (high.bimono (f:=P m)
    (show ((g.poly A).poly (t-B)).high _ (P m) from
      le_trans (c.outside t ht hl m) u) (le_mul_of_one_le_left ha hd))
  rw [high,c.inside t ht hl m,packet_value _ _ hl,Real.exp_le_exp,neg_sub] at y
  have z : (∑ i, min (d*t) (p i))/d ≤ ∑ i, min t (q i) := by
    unfold q
    linarith only [y]
  rw [div_eq_mul_inv, sum_mul] at z
  simp only [←div_eq_mul_inv] at z
  change ∑ i, min t (p i / d) ≤ _
  refine le_trans (sum_le_sum ?_) z
  intro i _
  rw [le_div_iff₀ d0,le_min_iff]
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) d0.le).trans_eq (mul_comm ..),
    (le_div_iff₀ d0).mp (min_le_right _ _)⟩

theorem Annulus.reversal {b : ℝ} (h : g.clean)
    (c : Annulus g d A B H P f) (ha : 0 ≤ A)
    (hd : 1 ≤ d) (hb : 0 < b) (size : d * threshold d b 8 ≤ H)
    {a : Sign} (pin : (g.poly (d*A)).high (H-B) (f a)) :
    (g.poly (d*A)).high (b-B) (f (flip a)) := by
  obtain ⟨m,hm⟩ := (h.poly (d*A)).mix f
  let p := fun i => (g.poly (d*A)).debit B H (f i)
  let q := fun i => (g.poly (d*A)).debit B H (mix f m i)
  have hi : threshold d b 8 ≤ p a := by
    rw [show p a = H from debit_paid pin]
    refine le_trans (le_mul_of_one_le_left ?_ hd) size
    have l : 0 < d := lt_of_lt_of_le zero_lt_one hd
    unfold threshold
    positivity
  have lo (i) : q i ≤ p i := debit_mono ((le_max_left ..).trans_eq (hm i).symm)
  have e := paired hd hb lo hi (fun t ht ht' => c.comparison ha hd t ht
    ((mul_le_mul_of_nonneg_left ht' (by linarith : 0 ≤ d)).trans size) m)
  exact debit_get (e.le.trans (debit_mono ((le_max_right ..).trans_eq (hm a).symm)))

end Gauge
end
end Erdos104C3
