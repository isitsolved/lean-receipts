import D1Pair104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset UnitCircleNetwork UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {K F X Y : Type} [Field K] [Field F] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E T : ℝ} {L : Finset I} {w : I → ℝ}
    {a : Y → Jet K}
    {R : I → X → Y → Prop} {u : X → Jet K}
    {U : Finset X} {V : Finset Y} {n r : ℕ} {s : Steps L w S T}
    {ev : K →+* F} {ε : ℝ}

theorem missed_and (pos : ∀ i ∈ L, 0 ≤ w i) (R : I → X → Y → Prop)
    (f g : X → Prop) :
    missed L w U V R (fun x => f x ∧ g x) ≤
    missed L w U V R f + missed L w U V R g := by
  simp only [missed,←sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have l : 0 ≤ fee L w R x y := mass_nn pos _
  by_cases i : f x <;> by_cases j : g x <;> simp [i,j,l]

theorem missed_few (hV : V.card ≤ n) (hB : 0 ≤ B)
    (fees : ∀ x y, fee L w R x y ≤ B)
    {f : X → Prop} (rare : r*(U.filter fun x => ¬f x).card ≤ n) :
    r * missed L w U V R f ≤ (n:ℝ)^2 * B := by
  let A := U.filter fun x => ¬f x
  have h : missed L w U V R f =
      ∑ x ∈ A, ∑ y ∈ V, fee L w R x y := by
    rw [missed,show A=U.filter (fun x => ¬f x) from rfl,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases i : f x <;> simp [i]
  rw [h]
  have a : (r:ℝ)*A.card ≤ n := by exact_mod_cast rare
  have b : (V.card:ℝ) ≤ n := by exact_mod_cast hV
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=A) fun x _ =>
    sum_le_sum (s:=V) fun y _ => fees x y) (Nat.cast_nonneg r)).trans ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  calc
    _ = (r*A.card:ℝ)*V.card*B := by ring
    _ ≤ _ := by rw [sq]; gcongr

structure Precision (ε : ℝ) where
  r : ℕ
  t : ℕ
  pr : 0<r
  pt : 0<t
  small : 5*300000 ≤ (ε/3)*r
  large : 5*allowance (20*r) ≤ (ε/3)*t

def Precision.b (c : Precision ε) := 20*c.r
def Precision.d (c : Precision ε) := factor c.b*c.t
def Precision.p (c : Precision ε) := max c.r c.t

theorem precision (pos : 0<ε) : Nonempty (Precision ε) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (5*300000/(ε/3))
  obtain ⟨t,ht⟩ := exists_nat_gt (5*allowance (20*r)/(ε/3))
  have a : 0 < allowance (20*r) := lt_of_lt_of_le (by norm_num) (allowance_good _)
  exact ⟨r,t,Nat.cast_pos.mp (lt_trans (by positivity) hr),
    Nat.cast_pos.mp (lt_trans (by positivity) ht),
    by rw [mul_comm (ε / 3)];exact ((div_lt_iff₀ (by positivity)).mp hr).le,
    by rw [mul_comm (ε / 3)];exact ((div_lt_iff₀ (by positivity)).mp ht).le⟩

theorem Precision.pos (e : Precision ε) : 0 < e.p :=
  e.pr.trans_le (le_max_left _ _)

theorem Precision.le (e : Precision ε) : e.b ≤ e.d := by
  apply le_trans _ (Nat.le_mul_of_pos_right (factor e.b) e.pt)
  unfold factor
  omega

theorem Test.single [CharZero K] [Infinite K] (e : Precision ε)
    (m : Test s v U V u a R B e.p n)
    (cx : Clear U (points ev u) (2*e.d) e.p n)
    (cy : Clear V (points ev a) (2*e.d) e.p n) :
    ∃ l : Velocity.Scalar F (2*e.d),
      missed L w U V R (fun x => l.fits (points ev u x) (ev (u x).2.1)) ≤ ε*n^2*B := by
  have hi : e.r ≤ e.p := le_max_left _ _
  have ht : e.t ≤ e.p := le_max_right _ _
  obtain ⟨c,k,f,g⟩ := m.first e.pr hi (rfl:e.b=20*e.r)
  obtain ⟨z,h,t⟩ := m.next e.pt ht (rfl:e.d=factor e.b*e.t) k f
    (cy.down (Nat.mul_le_mul_left _ e.le) ht)
  let l := encode ev z
  let root x := law z (u x)=0
  let reg x := ∃ t, l.ev (points ev u x) t ≠ 0
  have h0 := enc_good h (cx.down le_rfl ht)
  have hh := missed_few (U:=U) (f:=reg) m.right
    (show 0≤400*B by have := m.cost;positivity) m.pair h0
  refine ⟨l,(miss_mono (R:=R) (U:=U) (V:=V) s.pos (R':=R) (best:=fun x => root x ∧ reg x)
    (good:=fun x => l.fits (points ev u x) (ev (u x).2.1)) (fun _ _ _ _ a => a) ?_).trans ((missed_and s.pos R root reg).trans ?_)⟩
  · rintro x ⟨r,v⟩
    refine ⟨?_,v⟩
    change (encode ev z).ev (ev (u x).1.1,ev (u x).1.2) (ev (u x).2.1) = 0
    rw [encoded,show law z (u x)=0 from r,map_zero]
  refine (add_le_add_left (miss_split s.pos R (fun x => law c (u x)=0) root) _).trans ?_
  have k0 : 0 ≤ (n:ℝ)^2*B := mul_nonneg (sq_nonneg _) m.cost.le
  have v₁ := mul_le_mul_of_nonneg_right e.small k0
  have v₂ := mul_le_mul_of_nonneg_right e.large k0
  have v₃ := mul_le_mul_of_nonneg_right
    (show 400 ≤ (ε/3)*e.t by linarith only [e.large,allowance_good (20*e.r)]) k0
  have q₁ {x : ℝ} (r : (e.r:ℝ)*x ≤ 5*(n:ℝ)^2*(300000*B)) : x ≤ ε*n^2*B/3 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.pr : 0 < (e.r:ℝ))
    linarith only [r,v₁]
  have q₂ {x : ℝ} (r : (e.t:ℝ)*x ≤ 5*(n:ℝ)^2*(allowance e.b*B)) : x ≤ ε*n^2*B/3 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.pt : 0 < (e.t:ℝ))
    unfold Precision.b at r
    linarith only [r,v₂]
  have q₃ : missed L w U V R reg ≤ ε*n^2*B/3 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.pt : 0 < (e.t:ℝ))
    linarith only [hh,v₃]
  exact (add_le_add (add_le_add (q₁ g) (q₂ t)) q₃).trans_eq (by ring)

end
end Erdos104D1
#print axioms Erdos104D1.Test.single
