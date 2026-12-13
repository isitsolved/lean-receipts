import D2Grid104

/-! D0, without the parameter λ. Subtracting 4 does not change any
negative valuation. The product formula then equates the positive totals.
No assumption of a nonconstant chord is necessary. -/
namespace Erdos104C4.Bridge
open Erdos104.Sampling.Sweep Erdos104.OrderDet Finset CapScaleVal101
open Erdos104.A1 Erdos104C4.Link
noncomputable section
open scoped Classical

variable {P K R : Type} [Field K] {S : Finset P} {v : P → LocalOrder K}
    {x : K} {B : ℝ}

def outside (S : Finset P) (v : P → LocalOrder K) (x : K) :=
  ∀ p∉S, (v p).ord x = 0

def positive (S : Finset P) (v : P → LocalOrder K) (x : K) :=
  ∑ p∈S, max ((v p).ord x:ℝ) 0

theorem invOrd (u : LocalOrder K) (h : x≠0) : u.ord x⁻¹ = -u.ord x := by
  have e := u.mul (one_ne_zero : (1:K)≠0) one_ne_zero
  rw [one_mul] at e
  have j := u.mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h] at j
  omega

theorem balanced (pr : productBound S v) (h : x≠0) (off : outside S v x) :
    (∑ p∈S, ((v p).ord x:ℝ)) = 0 := by
  have a : ∀ p∉S, (v p).filter.high 0 x :=
    fun p hp => .inr (by rw [off p hp];simp)
  have b : ∀ p∉S, (v p).filter.high 0 x⁻¹ :=
    fun p hp => .inr (by rw [invOrd _ h,off p hp];simp)
  have g := pr _ (inv_ne_zero h) b
  simp only [invOrd _ h,Int.cast_neg,sum_neg_distrib] at g
  exact le_antisymm (pr x h a) (neg_nonpos.mp g)

theorem paidPositive (pr : productBound S v) (h : x≠0) (t : Toll S v B x) :
    positive S v x ≤ B := by
  obtain ⟨a,b,g⟩ := t.amount
  have r : positive S v x + ∑ p∈S, a p ≤ 0 := by
    unfold positive
    rw [←sum_add_distrib]
    refine le_trans (sum_le_sum ?_) (pr _ h t.outside)
    intro p hp
    have e := (g p hp).1
    have y : a p ≤ ((v p).ord x:ℝ) := Or.resolve_left (g p hp).2 h
    rcases le_total 0 ((v p).ord x:ℝ) with he|he
    · rw [max_eq_left he];exact add_le_of_nonpos_right e
    rw [max_eq_right he,zero_add];exact y
  linarith

theorem poles (u : LocalOrder K) (h : x≠0) (d : x-4≠0) :
    min (u.ord (x-4):ℝ) 0 = min (u.ord x:ℝ) 0 := by
  have e : u.filter.high 0 4 := by simpa using nat_high u.filter 4
  have y {z : K} : u.filter.high (min (u.ord z:ℝ) 0) z :=
    .inr (min_le_left ..)
  apply le_antisymm
  · apply le_min _ (min_le_right ..)
    have m := u.filter.add (y (z:=x-4))
      (u.filter.down (min_le_right _ _) e)
    rw [sub_add_cancel] at m
    exact Or.resolve_left m h
  apply le_min _ (min_le_right ..)
  exact Or.resolve_left (Cusp.diff (y (z:=x))
    (u.filter.down (min_le_right _ _) e)) d

theorem translate (pr : productBound S v) (h : x≠0) (d : x-4≠0)
    (o : outside S v x) (o' : outside S v (x-4)) :
    positive S v (x-4) = positive S v x := by
  have r : positive S v (x-4) - positive S v x =
      (∑ p∈S, ((v p).ord (x-4):ℝ)) - ∑ p∈S, ((v p).ord x:ℝ) := by
    unfold positive
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    have c := poles (v p) h d
    have m (u : ℝ) : max u 0 + min u 0 = u := by
      rcases le_total u 0 with t|t
      · rw [max_eq_right t,min_eq_left t,zero_add]
      rw [max_eq_left t,min_eq_right t,add_zero]
    linarith only [c,m ((v p).ord x:ℝ),m ((v p).ord (x-4):ℝ)]
  rw [balanced pr d o',balanced pr h o,sub_self] at r
  exact sub_eq_zero.mp r

theorem receipt_out {K : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    {S : Finset (Spot K)} {x : K} (nz : x≠0) (le : receipt x ⊆ S) :
    outside S (meters K) x := by
  intro p hp
  exact (ffDiv K).off x nz p (fun t => hp (le (List.mem_toFinset.mpr t)))

variable {L : P → Finset Tile} {z : R → K} {T : Finset R} {a : ℝ}

def stamp (u : LocalOrder K) (x : K) (a : ℝ) := (u.ord x:ℝ)/(2*a)

structure Ledger (T : Finset R) (z : R → K) (a : ℝ)
    (S : Finset P) (v : P → LocalOrder K) (L : P → Finset Tile) : Prop where
  cover : ∀ p∈S, ∃ r, Cut r (L p) ∧ ∀ x∈T, stamp (v p) (z x) a ≤ r ∧
    ∀ i∈L p, stamp (v p) (z x) a ≤ i.1 ∨ i.2 ≤ stamp (v p) (z x) a

theorem partition (T : Finset R) (z : R → K) (a : ℝ)
    (S : Finset P) (v : P → LocalOrder K) :
    ∃ L : P → Finset Tile,
    Ledger T (fun r => z r-4) 1 S v L ∧ Ledger T z a S v L := by
  let M (p : P) := T.image (fun r => stamp (v p) (z r-4) 1) ∪
    T.image (fun r => stamp (v p) (z r) a)
  choose r L c ok using (fun p => Cut.exists (M p))
  exact ⟨L,⟨fun p _ => ⟨r p,c p,fun x h => ok p _
    (mem_union.mpr (.inl (mem_image_of_mem _ h)))⟩⟩,
    ⟨fun p _ => ⟨r p,c p,fun x h => ok p _
      (mem_union.mpr (.inr (mem_image_of_mem _ h)))⟩⟩⟩

theorem Ledger.frame (f : Ledger T z a S v L) (p) (hp:p∈S) : ∃ r, Cut r (L p) := by
  obtain ⟨r,c,_⟩ := f.cover p hp
  exact ⟨r,c⟩

theorem pass_iff (u : LocalOrder K) {h : ℝ} (ha : 0<a) (d : x≠0) :
    u.inside (2*(a*h)) x ↔ h < stamp u x a := by
  change (x=0 ∨ 2*(a*h)<(u.ord x:ℝ)) ↔ _
  rw [stamp,lt_div_iff₀ (by positivity : 0 < 2*a),or_iff_right d]
  rw [show 2*(a*h)=h*(2*a) by ring]

theorem Ledger.flat (u : Ledger T z a S v L) (ha : 0<a)
    {p : P} {i : Tile} {r : R} {t : ℝ} (nz : z r≠0)
    (hp : p∈S) (hi : i∈L p) (hr : r∈T) (f : free i t) :
    (v p).inside (2*(a*t)) (z r) ↔ (v p).inside (2*(a*mid i)) (z r) := by
  obtain ⟨_,cut,b⟩ := u.cover p hp
  rw [pass_iff _ ha nz,pass_iff _ ha nz]
  exact cut.constant hi ((b _ hr).2 _ hi) f

def slab (v : P → LocalOrder K) (z : K) (a : ℝ) (p : P) (t : ℝ) :=
  if (v p).inside (2*(a*t)) z then (1:ℝ) else 0

theorem Ledger.integral (u : Ledger T z a S v L) (ha : 0<a)
    {r : R} (nz : z r≠0) (hr : r∈T) :
    (∑ i∈S.sigma L, len i.2 * slab v (z r) a i.1 (mid i.2)) =
      positive S v (z r)/(2*a) := by
  rw [sum_sigma,positive,sum_div]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,cut,b⟩ := u.cover p hp
  simp only [slab,pass_iff _ ha nz,mul_ite,mul_one,mul_zero]
  rw [cut.mass (b _ hr).1 (b _ hr).2,stamp]
  rcases le_total 0 ((v p).ord (z r):ℝ) with he|he
  · rw [max_eq_left he,max_eq_left (div_nonneg he (by positivity))]
  rw [max_eq_right he,max_eq_right (div_nonpos_of_nonpos_of_nonneg he (by positivity)),zero_div]

end
end Erdos104C4.Bridge
