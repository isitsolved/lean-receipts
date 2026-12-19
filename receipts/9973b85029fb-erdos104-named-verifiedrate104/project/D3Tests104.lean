import D3Bill104
import G3Select104

/-! Deterministic tests for D3.  The center in a G2 test can be the
uniform-all-vertices marginal; the Q marginal used in D3 is obtained by
another centered test.  Only one-coordinate indicators may be centered. -/

namespace Erdos104.D3
open Finset Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {X Y ι : Type} [Fintype X] (μ : Law X)

def test (u : X → Y) (c : Y → ℝ) (a : Y) (E : X → Prop) :=
  |μ.avg (fun x => (bit (u x = a)-c a)*bit (E x))|

theorem test_eq (u : X → Y) (c : Y → ℝ) (a : Y) (E : X → Prop) :
    test μ u c a E = |hit μ u a E - c a * μ.mass E| := by
  unfold test hit
  rw [← μ.avg_yes,← μ.avg_yes,← μ.avg_smul,← μ.avg_sub]
  congr 1
  apply μ.avg_congr
  intro x
  by_cases e : E x <;> by_cases q : u x = a <;> simp [Law.yes,bit,e,q]

theorem test_full (u : X → Y) (c : Y → ℝ) (a : Y) :
    test μ u c a (fun _ => True) = |freq μ u a - c a| := by
  rw [test_eq,μ.full,mul_one]
  simp only [hit,true_and,freq]

theorem test_rect (u : X → Y) (c : Y → ℝ) (a : Y) (q r : X → Prop) :
    test μ u c a (fun x => q x ∧ r x) =
    |μ.avg (fun x => (bit (u x = a)-c a)*bit (q x)*bit (r x))| := by
  unfold test
  congr 1
  apply μ.avg_congr
  intro x
  by_cases e : q x <;> by_cases f : r x <;> simp [bit,e,f]

theorem corrected (u q : X → Y) (c : Y → ℝ) (a : Y) (E : X → Prop) :
    |hit μ u a E - freq μ q a * μ.mass E| ≤ test μ u c a E + test μ q c a (fun _ => True) := by
  rw [test_eq,test_full]
  have x := abs_sub_le (hit μ u a E) (c a*μ.mass E) (freq μ q a*μ.mass E)
  rw [← sub_mul,abs_mul,abs_of_nonneg (μ.mass_nonneg E),abs_sub_comm (c a)] at x
  exact x.trans (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (μ.mass_le_one _)))

def Joint (A B : Axis X Y) (ε : ℝ) :=
  ∀ a b, |μ.mass (cell A B a b) - freq μ A.q a * freq μ B.q b| ≤ ε

variable {μ} {A B : Axis X Y} {ε : ℝ}

theorem Joint.flip (h : Joint μ A B ε) : Joint μ B A ε := by
  intro b a
  rw [show cell B A b a = cell A B a b from funext (fun _ => propext and_comm),mul_comm]
  exact h a b

theorem joint_of_disks {K : Type} [Field K] {v : LocalOrder K} {f g : X → K} {s t : ℝ}
    (nn : 0 ≤ ε) (ok : ¬atypical μ v f g s t ε)
    (ax : ∀ i j, A.q i = A.q j ↔ v.inside s (f i-f j))
    (bx : ∀ i j, B.q i = B.q j ↔ v.inside t (g i-g j)) :
    Joint μ A B ε := by
  intro a b
  by_contra! h
  have z := μ.heavy (A:=fun i => A.q i = a) (B:=fun i => B.q i = b) h
  obtain ⟨i,ia⟩ := Sweep.inhabited_disk μ _ (nn.trans_lt z.1)
  obtain ⟨j,jb⟩ := Sweep.inhabited_disk μ _ (nn.trans_lt z.2)
  refine ok ⟨f i,g j,?_⟩
  have f' : disk v (fun x => f x-f i) s = (fun x => A.q x=a) := by
    funext x
    exact propext ((ax x i).symm.trans (by rw [ia]))
  have g' : disk v (fun x => g x-g j) t = (fun x => B.q x=b) := by
    funext x
    exact propext ((bx x j).symm.trans (by rw [jb]))
  dsimp only
  rw [f',g']
  exact h

variable (μ : Law X) (L : Finset ι) (w : ι → ℝ)

def Envelope (u : ι → X → Y) (c : ι → Y → ℝ) (E : ι → (X → Prop) → Prop) (B : ℝ) :=
  ∀ (a : ι → Y) (e : ι → X → Prop), (∀ i, E i (e i)) →
    ∑ i ∈ L, w i * test μ (u i) (c i) (a i) (e i) ≤ B

def Trivial (_i : ι) (e : X → Prop) : Prop := e = fun _ => True

variable {μ L w} {u : ι → X → Y} {c : ι → Y → ℝ} {E : ι → (X → Prop) → Prop}
    {B₀ : ℝ}

theorem Envelope.worst [Nonempty Y] (en : Envelope μ L w u c E B₀)
    (defaultE : ∀ i, E i (fun _ => True)) (t : ℝ) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i ∈ L, w i*z i ≤ B₀) ∧
      ∀ i, z i ≤ t → ∀ a e, E i e → test μ (u i) (c i) a e ≤ t := by
  have p : ∀ i, ∃ a e, E i e ∧
      (test μ (u i) (c i) a e ≤ t → ∀ b f, E i f → test μ (u i) (c i) b f ≤ t) := by
    intro i
    by_cases g : ∀ b f, E i f → test μ (u i) (c i) b f ≤ t
    · exact ⟨Classical.arbitrary _,_,defaultE i,fun _ => g⟩
    push Not at g
    obtain ⟨b,f,m,k⟩ := g
    exact ⟨b,f,m,fun h => (k.not_ge h).elim⟩
  choose a e info using p
  exact ⟨fun i => test μ (u i) (c i) (a i) (e i),fun _ => abs_nonneg _,
    en _ _ (fun i => (info i).1),fun i => (info i).2⟩

structure G2 (μ : Law X) (L : Finset ι) (w : ι → ℝ)
    (A B : ι → Axis X Y) (c : ι → Y → ℝ) (M : ℝ) : Prop where
  p : Envelope μ L w (fun i => (A i).p) c (fun i => Rect (A i) (B i)) M
  q : Envelope μ L w (fun i => (A i).q) c Trivial M
  r : Envelope μ L w (fun i => (A i).r) c (fun i => Qevent (A i) (B i)) M

variable {A B : ι → Axis X Y} {M : ℝ}

theorem G2.check [Nonempty Y] (h : G2 μ L w A B c M) (ε : ℝ) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i ∈ L, w i*z i ≤ 6*M) ∧
      ∀ i, z i ≤ ε → Joint μ (A i) (B i) ε → Check μ (A i) (B i) ε := by
  obtain ⟨p,pn,pm,pb⟩ := h.p.worst (fun _ =>
    ⟨fun _ _ => True,fun _ _ => True,fun _ => by simp⟩) (ε/2)
  obtain ⟨q,qn,qm,qb⟩ := h.q.worst (fun _ => rfl) (ε/2)
  obtain ⟨r,rn,rm,rb⟩ := h.r.worst (fun _ =>
    ⟨fun _ _ => True,fun _ => Iff.rfl⟩) (ε/2)
  refine ⟨fun i => 2*(p i+q i+r i),fun i =>
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg (pn i) (qn i)) (rn i)),?_,?_⟩
  · simp only [mul_left_comm (w _) 2,mul_add,sum_add_distrib,← mul_sum]
    linarith only [pm,qm,rm]
  intro i k g
  have b (a) := qb i (by linarith only [k,pn i,rn i]) a _ rfl
  constructor
  · intro a e r'
    apply (corrected μ _ _ (c i) a e).trans
    have y := pb i (by linarith only [k,qn i,rn i]) a e r'
    linarith only [y,b a]
  · intro a e r'
    apply (corrected μ _ _ (c i) a e).trans
    have y := rb i (by linarith only [k,pn i,qn i]) a e r'
    linarith only [y,b a]
  · exact g

theorem G2.test_cost [Nonempty Y] {c' : ι → Y → ℝ} (h : G2 μ L w A B c M)
    (h' : G2 μ L w B A c' M) (he : 0 < ε) {S : ℝ} (budget : M ≤ ε*S/192)
    (bad : ι → Prop) (g3 : ∀ i ∈ L, 0 < w i → ¬bad i → Joint μ (A i) (B i) ε)
    (short : (∑ i ∈ L, w i*bit (bad i)) ≤ S/32) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i ∈ L, w i*r i ≤ ε*S/8) ∧
      ∀ i ∈ L, 0 < w i → r i ≤ ε → Check μ (A i) (B i) ε ∧ Check μ (B i) (A i) ε := by
  obtain ⟨p,pn,pm,pa⟩ := h.check ε
  obtain ⟨q,qn,qm,qa⟩ := h'.check ε
  refine ⟨fun i => p i+q i+(2*ε)*bit (bad i),?_,?_,?_⟩
  · intro i
    have n : 0 ≤ bit (bad i) := by unfold bit; split <;> norm_num
    exact add_nonneg (add_nonneg (pn i) (qn i)) (by positivity)
  · simp only [mul_left_comm (w _) (2*ε),mul_add,sum_add_distrib,← mul_sum]
    linarith only [pm,qm,budget,mul_le_mul_of_nonneg_left short he.le]
  intro i hi pos b
  have n : ¬bad i := by
    intro a
    simp only [bit,if_pos a,mul_one] at b
    linarith only [pn i,qn i,b,he]
  have g := g3 i hi pos n
  simp only [bit,if_neg n,mul_zero,add_zero] at b
  exact ⟨pa i (by linarith only [b,qn i]) g,qa i (by linarith only [b,pn i]) g.flip⟩

/-- Quantitative lower bound on the coincidence budget D, from the six
centered tests and one short exceptional set for Q. -/
theorem G2.mass [Nonempty Y] {c' : ι → Y → ℝ} (h : G2 μ L w A B c M)
    (h' : G2 μ L w B A c' M) (he : 0 < ε) {S : ℝ} (budget : M ≤ ε*S/192)
    (bad : ι → Prop) (g3 : ∀ i ∈ L, 0 < w i → ¬bad i → Joint μ (A i) (B i) ε)
    (short : (∑ i ∈ L, w i*bit (bad i)) ≤ S/32)
    {C δ D : ℝ} (cut : Works C δ ε) (hd : 0 ≤ δ)
    (a : ι → Y) (v : ι → ℝ)
    (hw : ∀ i ∈ L, 0 ≤ w i) (hv : ∀ i ∈ L, 0 ≤ v i)
    (cross : ∀ i ∈ L, Cross (A i) (B i))
    (use : ∀ i ∈ L, 0 < w i → Bounds μ (A i) (B i) C ∧ incidence μ (B i) ≤ 1/2)
    (zero : (∑ i ∈ L, (w i+v i)*μ.avg (T (A i) (B i))) = 0)
    (pair : (∑ i ∈ L, (w i+v i)*μ.avg (qr (A i) (B i))) = 0)
    (norm : (∑ i ∈ L, (w i+v i)*incidence μ (B i)) = S)
    (scale : (∑ i ∈ L, (w i+v i)*μ.mass (both (A i) (B i))) ≤ 2*D)
    (width : δ*(∑ i ∈ L, w i) ≤ S/8)
    (rest : (∑ i ∈ L, v i*μ.avg (J (A i) (B i) (a i))) ≤ S/8) :
    ε/32 * S ≤ D := by
  obtain ⟨r,rn,cost,ok⟩ := h.test_cost h' he budget bad g3 short
  apply lower μ L A B a w v r cut he hd hw hv cross _ zero pair norm scale width cost rest
  intro i hi hw'
  exact ⟨(use i hi hw').1,(use i hi hw').2,rn i,ok i hi hw'⟩

end
end Erdos104.D3
