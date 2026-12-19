import D1Step104
import C4Toll104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset
noncomputable section
variable {K : Type} [Field K] {P : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E : ℝ} {f g : P → ℝ}

structure Pool (S : Finset P) (B : ℝ) (f : P → ℝ) : Prop where
  pos : ∀ i, 0 ≤ f i
  free : ∀ i ∉ S, f i = 0
  cost : (∑ i ∈ S, f i) ≤ B

theorem Pool.add (a : Pool S B f) (b : Pool S D g) : Pool S (B+D) (fun i => f i+g i) :=
  ⟨fun i => add_nonneg (a.pos i) (b.pos i),fun i l => by simp [a.free i l,b.free i l],
    by rw [sum_add_distrib];exact add_le_add a.cost b.cost⟩

theorem Pool.mul (a : Pool S B f) {k : ℝ} (hk : 0 ≤ k) : Pool S (k*B) (fun i => k*f i) :=
  ⟨fun i => mul_nonneg hk (a.pos i),fun i l => by simp [a.free i l],
    by rw [←mul_sum];exact mul_le_mul_of_nonneg_left a.cost hk⟩

theorem Pool.none (S : Finset P) : Pool S 0 (fun _ => 0) :=
  ⟨fun _ => le_rfl,fun _ _ => rfl,by simp⟩

theorem Pool.weaken (a : Pool S B f) (h : B ≤ D) : Pool S D f :=
  ⟨a.pos,a.free,a.cost.trans h⟩

def Priced (S : Finset P) (v : P → LocalOrder K) (B : ℝ)
    {ι : Type} (u : ι → K) :=
  ∃ a, Pool S B a ∧ ∀ p j, (v p).filter.high (-(a p)) (u j)

def Paid (S : Finset P) (v : P → LocalOrder K) (B : ℝ) (z : Jet K) :=
  ∃ a, Pool S B a ∧ ∀ p, pay (v p) (a p) z

theorem poolCap {x : K×K} (c : cap S v B x) :
    ∃ a, Pool S B a ∧ ∀ i, fine (v i).filter (-(a i)) x := by
  classical
  obtain ⟨a,ha,f⟩ := c.localize
  refine ⟨fun i => if i∈S then -a i else 0,⟨?_,?_,?_⟩,?_⟩
  · intro i
    split
    · exact neg_nonneg.mpr (f i ‹_›).1
    exact le_rfl
  · intro i hi; simp [hi]
  · rw [sum_congr rfl (g:=fun i => -a i) (fun i hi => if_pos hi),sum_neg_distrib]
    linarith only [ha]
  intro i
  by_cases hi : i∈S
  · simpa [hi] using (f i hi).2
  simpa [hi] using c.outside _ hi

theorem paidOfCaps {z : Jet K} (a : cap S v B z.1) (b : cap S v D z.2) :
    Paid S v (B+D) z := by
  obtain ⟨s,c,g⟩ := poolCap a
  obtain ⟨t,d,h⟩ := poolCap b
  refine ⟨_,c.add d,?_⟩
  intro i
  have l := neg_le_neg (show s i ≤ s i+t i from le_add_of_nonneg_right (d.pos i))
  have r := neg_le_neg (show t i ≤ s i+t i from le_add_of_nonneg_left (c.pos i))
  exact ⟨(v i).filter.down l (g i).1,(v i).filter.down l (g i).2,
    (v i).filter.down r (h i).1,(v i).filter.down r (h i).2⟩

variable {d e b N : ℕ} {J H : Finset Idx} {a : Jet K} {c : Label b b → K}

structure Bank (S : Finset P) (v : P → LocalOrder K) (B : ℝ)
    (a : Jet K) (c : Label b b → K) (d e N : ℕ) (J : Finset Idx) where
  rows : J → Label d e → K
  tax : P → ℝ
  cheap : Pool S B tax
  integral : ∀ p j i, (v p).filter.high (-(tax p)) (rows j i)
  localize : ∀ p ∈ S, (v p).ord 4 = 0 → ∀ (z : Jet K) t u,
    0 < t → 0 ≤ u → pay (v p) u z → near (v p) t z a → law c z = 0 →
    ∃ w, carrier rows w ∧ ∀ j, (v p).filter.high (t-scale b d N*u-tax p) (mono4 z j-w j)

theorem bank [CharZero K] (pr : productBound S v)
    (de : e ≤ d) (cap : Paid S v B a)
    (fg : Pool S D g) {r : Idx → K}
    (hc : ∀ p i, (v p).filter.high (-(g p)) (c i)) (hr : ∀ p, low (v p) H r (g p))
    (re : ∀ x y, plot H r x y = x^(3*b) * law c (psi a x y))
    (A : Plan (box (8*d)) J H r N) (upper : scale b d N * (B+D+D) ≤ E) :
    Nonempty (Bank S v E a c d e N J) := by
  classical
  obtain ⟨f,w,pa⟩ := cap
  choose M good eval using fun i : Label d e => restrict_one de w.pos pa i
  have le (p) := (A.price (v p) (g p) (fg.pos p) (hr p)).1
  have lead (p) (hp : p∉S) : (v p).filter.high 0 A.lead := by
    simpa [fg.free p hp] using le p
  let l (p) := if p∈S then g p+((v p).ord A.lead:ℝ) else 0
  have ee (p) (hp : p∈S) : l p = g p+((v p).ord A.lead:ℝ) := if_pos hp
  have pl : Pool S D l := by
    constructor
    · intro p
      have r : -g p ≤ ((v p).ord A.lead:ℝ) := Or.resolve_left (le p) A.nz
      unfold l
      split
      · linarith only [r]
      exact le_rfl
    · intro p h; exact if_neg h
    rw [sum_congr rfl ee,sum_add_distrib]
    exact (add_le_add fg.cost (pr _ A.nz lead)).trans_eq (add_zero _)
  have m := (((w.add fg).add pl).mul (scale_pos b d N).le).weaken upper
  refine ⟨A.rows M,_,m,?_,?_⟩
  · intro p j i
    apply (v p).filter.down _ (A.rows_fee M (v p) (g p) (4*d*f p) (fg.pos p) (hr p)
      (fun i => good i p) j i)
    have h : 4*(d:ℝ) ≤ scale b d N := by unfold scale;linarith
    have n : (N:ℝ) ≤ scale b d N := by unfold scale;linarith
    linarith only [mul_le_mul_of_nonneg_right h (w.pos p),
      mul_le_mul_of_nonneg_right n (fg.pos p),mul_nonneg (scale_pos b d N).le (pl.pos p)]
  intro p hp h4 z t u ht hu pz h eq
  have f0 := w.pos p
  have pm (i) : low (v p) (box (8*d)) (M i) (4*d*(u+f p)) := by
    intro j hj
    apply (v p).filter.down _ (good i p j hj)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu) (by positivity))
  obtain ⟨q,hq,sp⟩ := step h4 (add_nonneg hu f0) ht
    (pz.weaken (le_add_of_nonneg_right f0)) ((pa p).weaken (le_add_of_nonneg_left hu))
    h de A pm eval (fg.pos p) (hr p) (hc p) re eq
  refine ⟨q,hq,fun i => (v p).filter.down ?_ (sp i)⟩
  rw [ee p hp]
  exact le_of_eq (by ring)

theorem blank [CharZero K] (pr : productBound S v) (de : e ≤ d) (cap : Paid S v B a)
    (upper : scale 0 d 0 * B ≤ E) :
    Nonempty (Bank S v E a (fun _ : Label 0 0 => 0) d e 0 (box (8*d))) := by
  refine bank pr de cap (Pool.none S) (fun p i => (v p).filter.zero _)
    (r:=fun _ => 0) (fun p j _ => (v p).filter.zero _) ?_ (Plan.empty K _) (by simpa)
  intro x y
  simp [law,plot]

theorem second [CharZero K] (pr : productBound S v) (de : e ≤ d) (cap : Paid S v B a)
    (pc : Priced S v D c)
    (nz : ∃ x y, x^(3*b) * law c (psi a x y) ≠ 0)
    (upper : scale b d (depth (8*b) (8*d)) * (B+(D+4*b*B)+(D+4*b*B)) ≤ E) :
    Nonempty (Bank S v E a c d e (depth (8*b) (8*d)) (strip (8*b) (depth (8*b) (8*d)))) := by
  obtain ⟨f,w,pa⟩ := cap
  obtain ⟨g,r,hc⟩ := pc
  obtain ⟨h,hr,he⟩ := restrict_many le_rfl w.pos pa hc
  have nh : ∃ j ∈ box (8*b), h j ≠ 0 := by
    by_contra! no
    obtain ⟨x,y,nn⟩ := nz
    dsimp only at he
    rw [←he] at nn
    exact nn (sum_eq_zero fun j hj => by rw [no j hj,zero_mul])
  obtain ⟨A⟩ := makePlan (8*d) h nh
  refine bank pr de ⟨f,w,pa⟩ (r.add (w.mul (show 0 ≤ 4*(b:ℝ) by positivity))) ?_
    hr he A upper
  intro p i
  exact (v p).filter.down (neg_le_neg (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (w.pos p)))) (hc p i)

end
end Erdos104D1
#print axioms Erdos104D1.bank
#print axioms Erdos104D1.second
