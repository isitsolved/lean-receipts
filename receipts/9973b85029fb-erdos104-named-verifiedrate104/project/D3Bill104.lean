import G3Moving104

/-! A finite signed-layer rigidity lemma.  Throughout, μ is the actual
record law; products appear only in explicit discrepancy or domination
hypotheses.  No independence between the roles is postulated. -/

namespace Erdos104.D3
open Finset Erdos104.Sampling
open scoped Classical
noncomputable section

structure Axis (X Y : Type) where
  p : X → Y
  q : X → Y
  r : X → Y
  c : X → Y

variable {X Y : Type} [Fintype X] (μ : Law X) (A B : Axis X Y)
    (E : X → Prop) (a b : Y)

def freq (q : X → Y) (a : Y) := μ.mass fun x => q x = a
def hit (p : X → Y) (a : Y) (E : X → Prop) :=
  μ.mass fun x => E x ∧ p x = a

def wrong (x : X) : Prop := (A.q x = A.r x ↔ B.q x = B.r x)
def line (A : Axis X Y) (a : Y) (x : X) : Prop := A.q x = a
def cell (x : X) := A.q x = a ∧ B.q x = b
def box (z : Y) (x : X) := cell A B a b x ∧ B.r x = z

def Qevent : Prop := ∃ u : Y → Y → Prop, ∀ x, E x ↔ u (A.q x) (B.q x)
def Rect : Prop := ∃ u v : Y → Y → Prop, ∀ x, E x ↔ u (A.q x) (B.q x) ∧ v (A.r x) (B.r x)

omit [Fintype X] in
theorem Qevent.flip (h : Qevent A B E) : Qevent B A E := by
  obtain ⟨u,h⟩ := h
  exact ⟨fun y z => u z y,h⟩

omit [Fintype X] in
theorem Rect.flip (h : Rect A B E) : Rect B A E := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨fun y z => u z y,fun y z => v z y,h⟩

omit [Fintype X] in
theorem qCell : Qevent A B (cell A B a b) := ⟨fun y z => y=a ∧ z=b,fun _ => Iff.rfl⟩
omit [Fintype X] in
theorem rBox (z : Y) : Rect A B (box A B a b z) :=
  ⟨fun y w => y=a ∧ w=b,fun _ w => w=z,fun _ => Iff.rfl⟩

structure Check (ε : ℝ) : Prop where
  testP : ∀ a E, Rect A B E → |hit μ A.p a E - freq μ A.q a * μ.mass E| ≤ ε
  testR : ∀ a E, Qevent A B E → |hit μ A.r a E - freq μ A.q a * μ.mass E| ≤ ε
  product : ∀ a b, |μ.mass (cell A B a b) - freq μ A.q a * freq μ B.q b| ≤ ε

structure Frame (ε : ℝ) : Prop where
  p : ∀ x, A.p x = A.c x ↔ B.p x ≠ B.c x
  q : ∀ x, A.q x = A.c x ↔ B.q x ≠ B.c x
  r : ∀ x, A.r x = A.c x ↔ B.r x ≠ B.c x
  bad : μ.mass (wrong A B) ≤ ε
  left : Check μ A B ε
  right : Check μ B A ε

variable {μ A B E a b} {ε τ C : ℝ}

private theorem rev {U V : Prop} (h : U ↔ ¬V) : V ↔ ¬U :=
  ⟨fun v u => h.mp u v,fun nu => by_contradiction fun nv => nu (h.mpr nv)⟩

theorem Frame.flip (h : Frame μ A B ε) : Frame μ B A ε where
  p x := rev (h.p x)
  q x := rev (h.q x)
  r x := rev (h.r x)
  bad := (μ.mono fun x h' => (Iff.symm h' : wrong A B x)).trans h.bad
  left := h.right
  right := h.left

theorem Frame.core (h : Frame μ A B ε) {x : X} (w : ¬ wrong A B x)
    (e : A.q x = A.r x) :
    A.q x = A.c x ∧ B.q x ≠ B.c x ∧ B.r x ≠ B.c x := by
  have n : B.q x ≠ B.r x := fun k => w ⟨fun _ => k,fun _ => e⟩
  have m : A.q x = A.c x := by
    by_contra u
    have q := (rev (h.q x)).mpr u
    have r := (rev (h.r x)).mpr (fun eq => u (e.trans eq))
    exact n (q.trans r.symm)
  exact ⟨m,(h.q x).mp m,(h.r x).mp (e.symm.trans m)⟩

private theorem cap {P Q W : X → Prop} (h : ∀ x, P x → ¬W x → Q x)
    (hw : μ.mass W ≤ ε) : μ.mass P ≤ μ.mass Q + ε :=
  calc
    _ ≤ μ.mass (fun x => Q x ∨ W x) := μ.mono fun x hx => or_iff_not_imp_right.mpr (h x hx)
    _ ≤ μ.mass Q + μ.mass W := μ.union Q W
    _ ≤ _ := add_le_add_right hw _

theorem Frame.same (h : Frame μ A B ε) (a b : Y) :
    hit μ A.p a (box A B a b b) ≤ hit μ B.p b (box A B a b b) + ε := by
  apply cap _ h.bad
  rintro x ⟨u,e⟩ w
  have g := h.flip.core (x:=x) (fun v => w (Iff.symm v)) (u.1.2.trans u.2.symm)
  have z : A.p x ≠ A.c x := fun f => g.2.1 (u.1.1.trans (e.symm.trans f))
  exact ⟨u,((rev (h.p x)).mpr z).trans (g.1.symm.trans u.1.2)⟩

theorem union_split (μ : Law X) (P Q : X → Prop) :
    μ.mass P + μ.mass Q = μ.mass (fun x => P x ∨ Q x) + μ.mass (fun x => P x ∧ Q x) := by
  unfold Law.mass
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

theorem Frame.other (h : Frame μ A B ε) (a b z : Y) (hz : b ≠ z) :
    hit μ B.p b (box A B a b z) + hit μ B.p z (box A B a b z) ≤
      hit μ A.p a (box A B a b z) + ε := by
  unfold hit
  rw [union_split]
  have zero : μ.mass (fun x => (box A B a b z x ∧ B.p x = b) ∧
      (box A B a b z x ∧ B.p x = z)) = 0 := by
    unfold Law.mass
    apply sum_eq_zero
    rintro x _
    exact if_neg (fun e => hz (e.1.2.symm.trans e.2.2))
  rw [zero,add_zero]
  apply cap _ h.bad
  intro x u w
  obtain ⟨d,v⟩ := and_or_left.mpr u
  have n : B.q x ≠ B.r x := fun e => hz (d.1.2.symm.trans (e.trans d.2))
  have e : A.q x = A.r x := by
    by_contra ne
    exact w ⟨fun k => (ne k).elim,fun k => (n k).elim⟩
  have g := h.core w e
  have f : B.p x ≠ B.c x := by
    intro k
    rcases v with v|v
    · exact g.2.1 (d.1.2.trans (v.symm.trans k))
    · exact g.2.2 (d.2.trans (v.symm.trans k))
  exact ⟨d,((h.p x).mpr f).trans (g.1.symm.trans d.1.1)⟩

theorem Frame.overlap (h : Frame μ A B ε) (a b : Y) :
    hit μ A.r a (cell A B a b) + hit μ B.r b (cell A B a b) ≤
      μ.mass (cell A B a b) + ε := by
  unfold hit
  rw [union_split]
  apply add_le_add
  · exact μ.mono fun _ u => u.elim And.left And.left
  · refine le_trans (μ.mono ?_) h.bad
    rintro x ⟨⟨u,v⟩,⟨_,j⟩⟩
    exact ⟨fun _ => u.2.trans j.symm,fun _ => u.1.trans v.symm⟩

theorem Frame.same_price (h : Frame μ A B ε) (a b : Y) :
    (freq μ A.q a - freq μ B.q b) * μ.mass (box A B a b b) ≤ 3*ε := by
  have r := rBox A B a b b
  have l := (abs_le.mp (h.left.testP a _ r)).1
  have m := (abs_le.mp (h.right.testP b _ (Rect.flip _ _ _ r))).2
  linarith only [h.same a b,l,m]

theorem Frame.other_price (h : Frame μ A B ε) (a b z : Y) (hz : b ≠ z) :
    (freq μ B.q b + freq μ B.q z - freq μ A.q a) * μ.mass (box A B a b z) ≤ 4*ε := by
  have r := rBox A B a b z
  have l := (abs_le.mp (h.left.testP a _ r)).2
  have m := (abs_le.mp (h.right.testP b _ (Rect.flip _ _ _ r))).1
  have n := (abs_le.mp (h.right.testP z _ (Rect.flip _ _ _ r))).1
  linarith only [h.other a b z hz,l,m,n]

theorem Frame.overlap_price (h : Frame μ A B ε) (a b : Y) :
    (freq μ A.q a + freq μ B.q b - 1) * μ.mass (cell A B a b) ≤ 3*ε := by
  have r := qCell A B a b
  have l := (abs_le.mp (h.left.testR a _ r)).1
  have m := (abs_le.mp (h.right.testR b _ (Qevent.flip _ _ _ r))).1
  linarith only [h.overlap a b,l,m]

structure Fine (τ ε : ℝ) : Prop where
  pos : 0 < τ
  cap : τ ≤ 1
  small : 64*ε ≤ τ^4

theorem Fine.one (h : Fine τ ε) : 64*ε ≤ 1 :=
  h.small.trans (pow_le_one₀ h.pos.le h.cap)

theorem Fine.squeeze (h : Fine τ ε) {δ m : ℝ}
    (hm : τ^3/4 ≤ m) (hd : δ*m ≤ 4*ε) : δ ≤ τ/4 := by
  have t := h.pos
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity : 0 < τ^3/4) hm)
  linarith only [hd,h.small,mul_le_mul_of_nonneg_left hm t.le]

theorem Frame.cell_heavy (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b) :
    τ^2/2 ≤ μ.mass (cell A B a b) := by
  have m := (abs_le.mp (h.left.product a b)).1
  have s := pow_le_pow_of_le_one f.pos.le f.cap (by decide : 2 ≤ 4)
  have y := mul_le_mul ha hb f.pos.le (f.pos.le.trans ha)
  linarith only [s,m,y,sq_nonneg τ,f.small]

theorem Frame.box_heavy (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b) {z : Y}
    (hz : τ ≤ freq μ B.q z) : τ^3/4 ≤ μ.mass (box A B a b z) := by
  have m := (abs_le.mp (h.right.testR z _ (Qevent.flip _ _ _ (qCell A B a b)))).1
  have s := pow_le_pow_of_le_one f.pos.le f.cap (by decide : 3 ≤ 4)
  have y := mul_le_mul hz (h.cell_heavy f ha hb) (by positivity) (f.pos.le.trans hz)
  change -ε ≤ μ.mass (box A B a b z) - freq μ B.q z * μ.mass (cell A B a b) at m
  linarith only [s,m,y,pow_nonneg f.pos.le 3,f.small]

theorem Frame.close (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b) :
    freq μ A.q a - freq μ B.q b ≤ τ/4 := by
  have e := (μ.mass_nonneg _).trans h.bad
  apply f.squeeze (h.box_heavy f ha hb hb)
  linarith only [h.same_price a b,e]

theorem Frame.unique (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b) {z : Y}
    (hz : τ ≤ freq μ B.q z) : b = z := by
  by_contra ne
  have g := f.squeeze (h.box_heavy f ha hb hz) (h.other_price a b z ne)
  linarith only [h.close f ha hb,g,hz,f.pos]

theorem Frame.low (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b) :
    freq μ A.q a ≤ 3/4 := by
  have e := (μ.mass_nonneg _).trans h.bad
  have z : τ^3/4 ≤ μ.mass (cell A B a b) := by
    have s := pow_le_pow_of_le_one f.pos.le f.cap (by decide : 2 ≤ 3)
    linarith only [s,h.cell_heavy f ha hb,sq_nonneg τ]
  have u := f.squeeze z ((h.overlap_price a b).trans (by linarith only [e] : 3*ε ≤ 4*ε))
  linarith only [u,h.close f ha hb,f.cap]

def Dom (μ : Law X) (q r : X → Y) (C : ℝ) :=
  ∀ a, μ.mass (fun x => q x = a ∧ r x = a) ≤ C * freq μ q a * freq μ r a

def rare (μ : Law X) (q r : X → Y) (τ : ℝ) (x : X) :=
  q x = r x ∧ freq μ q (q x) < τ

private theorem partition_le (μ : Law X) (r : X → Y) (s : Finset Y) :
    ∑ a : s, freq μ r a ≤ 1 := by
  unfold freq Law.mass
  rw [sum_comm,← μ.total]
  apply sum_le_sum
  intro x _
  by_cases h : r x ∈ s
  · rw [sum_eq_single_of_mem (⟨r x,h⟩ : s) (mem_univ _)]
    · simp
    · intro i _ ne
      exact if_neg (fun e => ne (Subtype.ext e.symm))
  · rw [sum_eq_zero]
    · exact μ.nn x
    · exact fun i _ => if_neg (fun e : r x = i.val => h (e.symm ▸ i.property))

theorem Dom.rare_bound {q r : X → Y} (d : Dom μ q r C) (hc : 0 ≤ C)
    (ht : 0 ≤ τ) : μ.mass (rare μ q r τ) ≤ C*τ := by
  let s := univ.image q
  let H : s → X → Prop := fun a x => (q x = a ∧ r x = a) ∧ freq μ q a < τ
  calc
    _ ≤ μ.mass (fun x => ∃ a, H a x) := by
      apply μ.mono
      rintro x ⟨e,h⟩
      exact ⟨⟨q x,mem_image_of_mem q (mem_univ x)⟩,⟨rfl,e.symm⟩,h⟩
    _ ≤ ∑ a, μ.mass (H a) := μ.any H
    _ ≤ ∑ a : s, C*τ*freq μ r a := by
      apply sum_le_sum
      intro a _
      by_cases small : freq μ q a < τ
      · apply le_trans (μ.mono fun _ hh => hh.1)
        apply le_trans (d a)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small.le hc)
          (μ.mass_nonneg _)
      · have z : μ.mass (H a) = 0 := by simp [Law.mass,H,small]
        rw [z]
        exact mul_nonneg (mul_nonneg hc ht) (μ.mass_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hc ht) (partition_le μ r s)

theorem Dom.match_bound {q r : X → Y} (d : Dom μ q r C) (hc : 0 ≤ C)
    (ht : 0 ≤ τ) (lt : ∀ a, freq μ q a < τ) : μ.mass (fun x => q x = r x) ≤ C*τ :=
  le_trans (μ.mono fun x eq => ⟨eq,lt (q x)⟩) (d.rare_bound hc ht)

theorem Frame.split_low (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b) :
    1/16 - ε ≤ μ.mass (fun x => ¬ (A.q x = a ∨ B.q x = b)) := by
  have s := union_split μ (fun x => A.q x = a) (fun x => B.q x = b)
  change freq μ A.q a + freq μ B.q b =
    μ.mass (fun x => A.q x = a ∨ B.q x = b) + μ.mass (cell A B a b) at s
  have m := (abs_le.mp (h.left.product a b)).1
  have m1 := h.low f ha hb
  have m2 := h.flip.low f hb ha
  have v : 1/4 * (1/4:ℝ) ≤ (1-freq μ A.q a) * (1-freq μ B.q b) := by
    exact mul_le_mul (by linarith only [m1]) (by linarith only [m2]) (by norm_num)
      (by linarith only [m1])
  linarith only [s,m,v,μ.complement (fun x => A.q x = a ∨ B.q x = b)]

theorem Frame.split_high (h : Frame μ A B ε) (f : Fine τ ε)
    (ha : τ ≤ freq μ A.q a) (hb : τ ≤ freq μ B.q b)
    (d : Dom μ A.q A.r C) (d' : Dom μ B.q B.r C) (hc : 0 ≤ C) :
    μ.mass (fun x => ¬ (A.q x = a ∨ B.q x = b)) ≤ C*τ+C*τ+ε := by
  have g := (μ.union (rare μ A.q A.r τ) (rare μ B.q B.r τ)).trans
    (add_le_add (d.rare_bound hc f.pos.le) (d'.rare_bound hc f.pos.le))
  apply le_trans _ (add_le_add g h.bad)
  apply cap _ le_rfl
  intro x hx w
  by_cases m : A.q x = A.r x
  · exact Or.inl ⟨m,lt_of_not_ge fun r => hx (Or.inl (h.flip.unique f hb ha r).symm)⟩
  · have v : B.q x = B.r x := by
      by_contra ne
      exact w ⟨fun k => (m k).elim,fun k => (ne k).elim⟩
    exact Or.inr ⟨v,lt_of_not_ge fun r => hx (Or.inr (h.unique f ha hb r).symm)⟩

theorem Frame.sparse_axis (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Dom μ A.q A.r C) (d' : Dom μ B.q B.r C) (hc : 0 ≤ C) (tiny : C*τ ≤ 1/128) :
    (∀ z, freq μ B.q z < τ) ∨ (∀ z, freq μ A.q z < τ) := by
  by_contra! g
  obtain ⟨⟨b,hb⟩,⟨a,ha⟩⟩ := g
  linarith only [h.split_low f ha hb,h.split_high f ha hb d d' hc,tiny,f.one]

end
end Erdos104.D3

/-! Outside one small exceptional set of records every incidence
matches a single axis and the three other labels are pairwise distinct. -/

namespace Erdos104.D3
open Finset Erdos104.Sampling
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] {μ : Law X} {A B : Axis X Y} {ε τ C : ℝ}

structure Bounds (μ : Law X) (A B : Axis X Y) (C : ℝ) : Prop where
  qr : Dom μ A.q A.r C
  qp : Dom μ A.q A.p C
  rp : Dom μ A.r A.p C
  qr' : Dom μ B.q B.r C
  qp' : Dom μ B.q B.p C
  rp' : Dom μ B.r B.p C

theorem Bounds.flip (d : Bounds μ A B C) : Bounds μ B A C :=
  ⟨d.qr',d.qp',d.rp',d.qr,d.qp,d.rp⟩

theorem Check.marginals (h : Check μ A B ε) (a : Y) :
    |freq μ A.p a - freq μ A.q a| ≤ ε ∧ |freq μ A.r a - freq μ A.q a| ≤ ε := by
  have r : Rect A B (fun _ => True) :=
    ⟨fun _ _ => True,fun _ _ => True,fun _ => by simp⟩
  have q : Qevent A B (fun _ => True) := ⟨fun _ _ => True,fun _ => Iff.rfl⟩
  constructor
  · simpa only [hit,true_and,μ.full,mul_one,freq] using h.testP a _ r
  · simpa only [hit,true_and,μ.full,mul_one,freq] using h.testR a _ q

theorem Frame.mismatch (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Dom μ B.q B.r C) (hc : 0 ≤ C) (lt : ∀ b, freq μ B.q b < τ) :
    μ.mass (fun x => A.q x ≠ A.r x) ≤ C*τ + ε := by
  apply le_trans _ (add_le_add (d.match_bound hc f.pos.le lt) h.bad)
  apply le_trans _ (μ.union _ _)
  apply μ.mono
  intro x n
  exact or_iff_not_imp_left.mpr fun u => ⟨fun k => (n k).elim,fun k => (u k).elim⟩

theorem Frame.large_atom (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Bounds μ A B C) (hc : 1 ≤ C) (tiny : C*τ ≤ 1/128)
    (lt : ∀ b, freq μ B.q b < τ) : ∃ a, 1 ≤ (4*C)*freq μ A.q a := by
  have p : 0 < C := by linarith
  have s := h.mismatch f d.qr' p.le lt
  by_contra! g
  have t : ∀ a, freq μ A.q a < 1/(4*C) := by
    intro a
    rw [lt_div_iff₀ (by positivity),mul_comm]
    apply g
  have z := d.qr.match_bound p.le (by positivity) t
  rw [show C * (1/(4*C)) = 1/4 by field_simp] at z
  linarith only [z,s,μ.complement (fun x => A.q x = A.r x),tiny,f.one]

def loss (C τ ε : ℝ) := (4*C)*(C*τ+2*ε)

theorem Frame.atom (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Bounds μ A B C) (hc : 1 ≤ C) (tiny : C*τ ≤ 1/128)
    (lt : ∀ b, freq μ B.q b < τ) : ∃ a, 1 - freq μ A.q a ≤ loss C τ ε := by
  have p : 0 < C := by linarith
  obtain ⟨a,m⟩ := h.large_atom f d hc tiny lt
  refine ⟨a,?_⟩
  let E := fun x => A.q x = a
  have q : Qevent A B E := ⟨fun y _ => y=a,fun _ => Iff.rfl⟩
  have u := (abs_le.mp (h.left.testR a E q)).2
  have w : freq μ A.q a ≤ hit μ A.r a E + (C*τ+ε) := by
    apply le_trans _ (add_le_add le_rfl (h.mismatch f d.qr' p.le lt))
    apply le_trans _ (μ.union _ _)
    exact μ.mono fun x n => or_iff_not_imp_right.mpr fun r => ⟨n,(not_not.mp r).symm.trans n⟩
  change hit μ A.r a E - freq μ A.q a * freq μ A.q a ≤ ε at u
  have b : freq μ A.q a * (1 - freq μ A.q a) ≤ C*τ+2*ε := by linarith only [w,u]
  have j : 0 ≤ 1 - freq μ A.q a := sub_nonneg.mpr (μ.mass_le_one _)
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right m j,mul_le_mul_of_nonneg_left b p.le]

def good (A B : Axis X Y) (x : X) :=
  A.p x = A.c x ∧ A.q x = A.c x ∧ A.r x = A.c x ∧
    B.q x ≠ B.r x ∧ B.q x ≠ B.p x ∧ B.r x ≠ B.p x

def out (μ : Law X) (A B : Axis X Y) := μ.mass fun x => ¬ good A B x

def expense (C τ ε : ℝ) := 3*loss C τ ε+2*ε+2*C*τ+C*(τ+ε)

theorem Frame.oriented (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Bounds μ A B C) (hc : 1 ≤ C) (tiny : C*τ ≤ 1/128)
    (lt : ∀ b, freq μ B.q b < τ) : out μ A B ≤ expense C τ ε := by
  obtain ⟨a,ha⟩ := h.atom f d hc tiny lt
  have p : 0 ≤ C := by linarith
  have e := (μ.mass_nonneg _).trans h.bad
  have s := h.left.marginals a
  have n : μ.mass (fun x => A.p x ≠ a) ≤ loss C τ ε + ε := by
    have q : freq μ A.p a + μ.mass (fun x => A.p x ≠ a) = 1 :=
      μ.complement (fun x => A.p x = a)
    linarith only [ha,q,(abs_le.mp s.1).1]
  have m : μ.mass (fun x => A.q x ≠ a) ≤ loss C τ ε := by
    have q : freq μ A.q a + μ.mass (fun x => A.q x ≠ a) = 1 :=
      μ.complement (fun x => A.q x = a)
    linarith only [ha,q]
  have j : μ.mass (fun x => A.r x ≠ a) ≤ loss C τ ε + ε := by
    have q : freq μ A.r a + μ.mass (fun x => A.r x ≠ a) = 1 :=
      μ.complement (fun x => A.r x = a)
    linarith only [ha,q,(abs_le.mp s.2).1]
  have k : ∀ b, freq μ B.r b < τ+ε := fun b => by
    linarith only [lt b,(abs_le.mp (h.right.marginals b).2).2]
  have t := d.qr'.match_bound p f.pos.le lt
  have u := d.qp'.match_bound p f.pos.le lt
  have v := d.rp'.match_bound p (add_nonneg f.pos.le e) k
  have bound {U V : X → Prop} {x y : ℝ} (b : μ.mass U ≤ x) (c : μ.mass V ≤ y) :
      μ.mass (fun i => U i ∨ V i) ≤ x + y := (μ.union U V).trans (add_le_add b c)
  have w := bound n (bound m (bound j (bound t (bound u v))))
  apply le_trans (μ.mono ?_ |>.trans w)
  · unfold expense
    exact le_of_eq (by ring)
  intro x bad
  by_contra! g
  have eq := g.2.1.trans g.2.2.1.symm
  have qq := h.core (x:=x) (fun b => g.2.2.2.1 (b.mp eq)) eq
  exact bad ⟨g.1.trans (g.2.1.symm.trans qq.1),qq.1,eq.symm.trans qq.1,g.2.2.2⟩

theorem Frame.collapse (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Bounds μ A B C) (hc : 1 ≤ C) (tiny : C*τ ≤ 1/128) :
    out μ A B ≤ expense C τ ε ∨ out μ B A ≤ expense C τ ε := by
  rcases h.sparse_axis f d.qr d.qr' (by linarith) tiny with lt|lt
  · exact Or.inl (h.oriented f d hc tiny lt)
  · exact Or.inr (h.flip.oriented f d.flip hc tiny lt)

def incidence (μ : Law X) (A : Axis X Y) : ℝ :=
  (μ.mass (fun x => A.p x = A.c x) + μ.mass (fun x => A.q x = A.c x)
    + μ.mass (fun x => A.r x = A.c x))/3

theorem Frame.minor (h : Frame μ A B ε) : incidence μ B ≤ out μ A B := by
  have p : μ.mass (fun x => B.p x = B.c x) ≤ out μ A B :=
    μ.mono fun x n g => (h.p x).mp g.1 n
  have q : μ.mass (fun x => B.q x = B.c x) ≤ out μ A B :=
    μ.mono fun x n g => (h.q x).mp g.2.1 n
  have r : μ.mass (fun x => B.r x = B.c x) ≤ out μ A B :=
    μ.mono fun x n g => (h.r x).mp g.2.2.1 n
  unfold incidence
  linarith only [p,q,r]

theorem Frame.add (h : Frame μ A B ε) : incidence μ A + incidence μ B = 1 := by
  have c {P Q : X → Prop} (s : ∀ x, P x ↔ ¬ Q x) : μ.mass P + μ.mass Q = 1 := by
    rw [show P=(fun i => ¬Q i) from funext (fun i => propext (s i)),add_comm]
    exact μ.complement Q
  have p := c (P:=fun x => A.p x = A.c x) (Q:=fun x => B.p x = B.c x) h.p
  have q := c (P:=fun x => A.q x = A.c x) (Q:=fun x => B.q x = B.c x) h.q
  have r := c (P:=fun x => A.r x = A.c x) (Q:=fun x => B.r x = B.c x) h.r
  unfold incidence
  linarith only [p,q,r]

def fault (A B : Axis X Y) (x : X) :=
  wrong A B x ∨ (A.q x = A.p x ↔ B.q x = B.p x) ∨ (A.r x = A.p x ↔ B.r x = B.p x)

theorem fault_out (μ : Law X) (A B : Axis X Y) : μ.mass (fault A B) ≤ out μ A B := by
  apply μ.mono
  rintro x n ⟨p,q,r,i,j,k⟩
  rcases n with n|n|n
  · exact i (n.mp (q.trans r.symm))
  · exact j (n.mp (q.trans p.symm))
  · exact k (n.mp (r.trans p.symm))

theorem Frame.minority (h : Frame μ A B ε) (f : Fine τ ε)
    (d : Bounds μ A B C) (hc : 1 ≤ C) (tiny : C*τ ≤ 1/128)
    (median : incidence μ B ≤ 1/2) :
    incidence μ B ≤ expense C τ ε ∧ μ.mass (fault A B) ≤ expense C τ ε := by
  rcases h.collapse f d hc tiny with u|u
  · exact ⟨h.minor.trans u,(fault_out μ A B).trans u⟩
  · refine ⟨by linarith only [median,h.add,h.flip.minor,u],?_⟩
    apply le_trans _ ((fault_out μ B A).trans u)
    apply μ.mono
    rintro x (n|n|n)
    · exact Or.inl (Iff.symm n)
    · exact Or.inr (Or.inl (Iff.symm n))
    · exact Or.inr (Or.inr (Iff.symm n))

theorem price (h : Fine τ ε) (hc : 1 ≤ C) : expense C τ ε ≤ 42*C^2*τ := by
  have t := h.pos.le
  have p : 0 ≤ C := by linarith
  have u : ε ≤ τ := by
    have r := pow_le_pow_of_le_one t h.cap (by decide : 1 ≤ 4)
    rw [pow_one] at r
    linarith only [r,h.small,t]
  have a := mul_le_mul_of_nonneg_left u p
  have b := mul_le_mul_of_nonneg_right hc t
  have c := mul_le_mul_of_nonneg_left b p
  unfold expense loss
  linarith only [a,b,c,u,t]

theorem threshold (hc : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ ε : ℝ, 0 < ε ∧ Fine τ ε ∧ C*τ ≤ 1/128 ∧ expense C τ ε ≤ δ := by
  have p : 0 < C := by linarith
  let τ := min 1 (min (1/(128*C)) (δ/(42*C^2)))
  have t : 0 < τ := by unfold τ; positivity
  have h : Fine τ (τ^4/64) := ⟨t,min_le_left _ _,by linarith⟩
  refine ⟨τ,τ^4/64,by positivity,h,?_,(price h hc).trans ?_⟩
  · have r : τ ≤ 1/(128*C) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp r]
  · have r : τ ≤ δ/(42*C^2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp r

theorem finite (hc : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X Y : Type} [Fintype X] (μ : Law X) (A B : Axis X Y),
      Bounds μ A B C → Frame μ A B ε → incidence μ B ≤ 1/2 →
        incidence μ B ≤ δ ∧ μ.mass (fault A B) ≤ δ := by
  obtain ⟨τ,ε,he,f,s,t⟩ := threshold hc hδ
  refine ⟨ε,he,?_⟩
  intro X Y _ μ A B d h m
  obtain ⟨x,y⟩ := h.minority f d hc s m
  exact ⟨x.trans t,y.trans t⟩

end
end Erdos104.D3

/-! Signed-layer accounting. The actual three-edge and incidence
means are taken over the same record law. -/

namespace Erdos104.D3
open Finset Erdos104.Sampling
open scoped Classical
noncomputable section
variable {X Y : Type} (A B : Axis X Y)

def bit (P : Prop) : ℝ := if P then 1 else 0

def edge (i j u v : Y) := bit (i=j) + bit (u=v) - 1

def F (x : X) := (bit (B.p x = B.c x) + bit (B.q x = B.c x)
  + bit (B.r x = B.c x))/3

def T (x : X) :=
  (edge (A.p x) (A.q x) (B.p x) (B.q x) + edge (A.p x) (A.r x) (B.p x) (B.r x)
    + edge (A.q x) (A.r x) (B.q x) (B.r x))/3

def I (a : Y) (x : X) :=
  (bit (A.p x ≠ a) + bit (A.q x ≠ a) + bit (A.r x ≠ a))/3

def J (a : Y) (x : X) := T A B x + 2 * I A a x

structure Cross : Prop where
  p : ∀ x, A.p x = A.c x ↔ B.p x ≠ B.c x
  q : ∀ x, A.q x = A.c x ↔ B.q x ≠ B.c x
  r : ∀ x, A.r x = A.c x ↔ B.r x ≠ B.c x

variable {A B}

theorem edge_floor (i j u v a : Y) : 0 ≤ edge i j u v + bit (i≠a) + bit (j≠a) := by
  unfold edge bit
  by_cases e : i = a
  · by_cases f : j = a
    · simp [e,f]; split <;> norm_num
    · rw [if_pos f,if_neg (not_not.mpr e)]
      split_ifs <;> norm_num
  · rw [if_pos e]
    split_ifs <;> norm_num

theorem J_nonneg (A B : Axis X Y) (a : Y) (x : X) : 0 ≤ J A B a x := by
  unfold J T I
  linarith only [edge_floor (A.p x) (A.q x) (B.p x) (B.q x) a,
    edge_floor (A.p x) (A.r x) (B.p x) (B.r x) a,
    edge_floor (A.q x) (A.r x) (B.q x) (B.r x) a]

theorem edge_omitted {i j u v c d : Y} (hi : i=c ↔ u≠d) (hj : j=c ↔ v≠d)
    (a : Y) : (bit (u=d) + bit (v=d))/2 ≤ edge i j u v + 2*(bit (i≠a) + bit (j≠a)) := by
  by_cases z : i = a ∧ j = a
  · have eq := z.1.trans z.2.symm
    by_cases e : i=c
    · have k := hi.mp e
      have l := hj.mp (eq.symm.trans e)
      simp only [bit,if_neg k,if_neg l,edge,if_pos eq,if_neg (not_not.mpr z.1),
        if_neg (not_not.mpr z.2)]
      split <;> norm_num
    · have k : u=d := by_contradiction fun n => e (hi.mpr n)
      have l : v=d := by_contradiction fun n => e (eq.trans (hj.mpr n))
      norm_num [bit,edge,z.1,z.2,k,l]
  have n : 1 ≤ bit (i≠a) + bit (j≠a) := by
    unfold bit
    split_ifs <;> norm_num
    exact (z ⟨by tauto,by tauto⟩).elim
  have w : -1 ≤ edge i j u v := by unfold edge bit; split_ifs <;> norm_num
  have k (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num
  linarith only [n,w,k (u=d),k (v=d)]

theorem Cross.omitted (h : Cross A B) (a : Y) (x : X) :
    F B x + T A B x ≤ 2*J A B a x := by
  unfold F J I T
  linarith only [edge_omitted (h.p x) (h.q x) a,
    edge_omitted (h.p x) (h.r x) a,edge_omitted (h.q x) (h.r x) a]

def qr (A B : Axis X Y) (x : X) := edge (A.q x) (A.r x) (B.q x) (B.r x)
def both (A B : Axis X Y) (x : X) := A.q x = A.r x ∧ B.q x = B.r x

theorem T_le (A B : Axis X Y) (x : X) : T A B x ≤ Law.yes (fault A B) x := by
  by_cases n : fault A B x
  · have m (i j u v : Y) : edge i j u v ≤ 1 := by unfold edge bit; split_ifs <;> norm_num
    rw [Law.yes,if_pos n,T]
    linarith only [m (A.p x) (A.q x) (B.p x) (B.q x),m (A.p x) (A.r x) (B.p x) (B.r x),
      m (A.q x) (A.r x) (B.q x) (B.r x)]
  have z {i j u v : Y} (h : ¬(j=i ↔ v=u)) : edge i j u v = 0 := by
    unfold edge bit
    rw [eq_comm (a:=j),eq_comm (a:=v)] at h
    by_cases p : i=j <;> by_cases q : u=v <;> simp [p,q] at h ⊢
  rw [Law.yes,if_neg n,T,z (fun k => n (Or.inr (Or.inl k))),
    z (fun k => n (Or.inr (Or.inr k)))]
  have k : ¬(A.r x = A.q x ↔ B.r x = B.q x) := fun u => n (Or.inl
    ⟨fun e => (u.mp e.symm).symm,fun e => (u.mpr e.symm).symm⟩)
  rw [z k]
  norm_num

variable [Fintype X] (μ : Law X)

theorem average_incidence (B : Axis X Y) : μ.avg (F B) = incidence μ B := by
  have g (P : X → Prop) : μ.avg (fun x => bit (P x)) = μ.mass P := μ.avg_yes P
  have eq : F B = fun x => (1/3:ℝ) * (bit (B.p x = B.c x) + bit (B.q x = B.c x)
      + bit (B.r x = B.c x)) := by
    funext x
    unfold F
    ring
  rw [eq,Law.avg_smul,Law.avg_add,Law.avg_add,g,g,g,incidence]
  ring

theorem qr_identity (A B : Axis X Y) :
    μ.avg (qr A B) = 2*μ.mass (both A B) - μ.mass (wrong A B) := by
  rw [← μ.avg_yes,← μ.avg_yes,← μ.avg_smul,← μ.avg_sub]
  apply μ.avg_congr
  intro x
  by_cases e : A.q x = A.r x <;> by_cases k : B.q x = B.r x <;>
    norm_num [Law.yes,qr,both,wrong,edge,bit,e,k]

theorem score_le (A B : Axis X Y) : μ.avg (T A B) ≤ μ.mass (fault A B) :=
  (μ.avg_mono (T_le A B)).trans (μ.avg_yes _).le

theorem omitted_mean (h : Cross A B) (a : Y) :
    incidence μ B + μ.avg (T A B) ≤ 2 * μ.avg (J A B a) := by
  rw [← average_incidence,← μ.avg_add,← μ.avg_smul]
  exact μ.avg_mono (h.omitted a)

def Works (C δ ε : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] (μ : Law X) (A B : Axis X Y),
    Bounds μ A B C → Frame μ A B ε → incidence μ B ≤ 1/2 →
      incidence μ B ≤ δ ∧ μ.mass (fault A B) ≤ δ

variable {C δ ε : ℝ}

theorem retained (h : Cross A B) (d : Bounds μ A B C) (m : incidence μ B ≤ 1/2)
    (cut : Works C δ ε) (he : 0 < ε) (hd : 0 ≤ δ)
    {r : ℝ} (hr : 0 ≤ r) (tests : r ≤ ε → Check μ A B ε ∧ Check μ B A ε) :
    ε * (incidence μ B + μ.avg (T A B)) ≤ 2*ε*δ + 2*r + 2*μ.mass (wrong A B) := by
  have z := mul_nonneg he.le hd
  have p := μ.mass_nonneg (wrong A B)
  have t : ε * (incidence μ B + μ.avg (T A B)) ≤ 2*ε := by
    have g := (score_le μ A B).trans (μ.mass_le_one _)
    linarith only [mul_le_mul_of_nonneg_left m he.le,
      mul_le_mul_of_nonneg_left g he.le,he]
  by_cases q : r ≤ ε
  · by_cases b : μ.mass (wrong A B) ≤ ε
    · obtain ⟨l,j⟩ := tests q
      obtain ⟨f,w⟩ := cut μ A B d ⟨h.p,h.q,h.r,b,l,j⟩ m
      linarith only [mul_le_mul_of_nonneg_left f he.le,
        mul_le_mul_of_nonneg_left ((score_le μ A B).trans w) he.le,hr,p]
    · linarith only [t,b,z,hr]
  · linarith only [t,q,z,p]

/-- Pointwise checks need only be supplied on layers assigned positive
retained weight, even if the weights are fractional. -/
theorem split_charge (h : Cross A B) (a : Y) (cut : Works C δ ε)
    (he : 0 < ε) (hd : 0 ≤ δ) {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (use : 0 < u → Bounds μ A B C ∧ incidence μ B ≤ 1/2 ∧ 0 ≤ r ∧
      (r ≤ ε → Check μ A B ε ∧ Check μ B A ε)) :
    ε*((u+v)*incidence μ B + (u+v)*μ.avg (T A B)) ≤
      2*ε*δ*u + 2*(u*r) + 2*((u+v)*μ.mass (wrong A B)) + 2*ε*(v*μ.avg (J A B a)) := by
  have hi : ε*u * (incidence μ B + μ.avg (T A B)) ≤
      u * (2*ε*δ+2*r+2*μ.mass (wrong A B)) := by
    rcases hu.eq_or_lt with w|w
    · simp [← w]
    obtain ⟨d,m,hr,te⟩ := use w
    rw [mul_comm ε u,mul_assoc]
    exact mul_le_mul_of_nonneg_left (retained μ h d m cut he hd hr te) hu
  have ho := mul_le_mul_of_nonneg_left (omitted_mean μ h a) (mul_nonneg he.le hv)
  linarith only [hi,ho,mul_nonneg hv (μ.mass_nonneg (wrong A B))]

variable {ι : Type} (L : Finset ι) (A B : ι → Axis X Y) (a : ι → Y) (u v r : ι → ℝ)

theorem qr_total (h : (∑ i ∈ L, (u i+v i)*μ.avg (qr (A i) (B i))) = 0) :
    (∑ i ∈ L, (u i+v i)*μ.mass (wrong (A i) (B i))) =
      2*(∑ i ∈ L, (u i+v i)*μ.mass (both (A i) (B i))) := by
  simp only [qr_identity,mul_sub,sum_sub_distrib] at h
  rw [← sub_eq_zero.mp h,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem bill (cut : Works C δ ε) (he : 0 < ε) (hd : 0 ≤ δ)
    (hu : ∀ i ∈ L, 0 ≤ u i) (hv : ∀ i ∈ L, 0 ≤ v i)
    (cross : ∀ i ∈ L, Cross (A i) (B i))
    (use : ∀ i ∈ L, 0 < u i → Bounds μ (A i) (B i) C ∧ incidence μ (B i) ≤ 1/2 ∧
      0 ≤ r i ∧ (r i ≤ ε → Check μ (A i) (B i) ε ∧ Check μ (B i) (A i) ε))
    (zero : (∑ i ∈ L, (u i+v i)*μ.avg (T (A i) (B i))) = 0)
    (pair : (∑ i ∈ L, (u i+v i)*μ.avg (qr (A i) (B i))) = 0) :
    ε*(∑ i ∈ L, (u i+v i)*incidence μ (B i)) ≤
      2*ε*δ*(∑ i ∈ L, u i) + 2*(∑ i ∈ L, u i*r i) +
      4*(∑ i ∈ L, (u i+v i)*μ.mass (both (A i) (B i))) +
      2*ε*(∑ i ∈ L, v i*μ.avg (J (A i) (B i) (a i))) := by
  have g := sum_le_sum (s:=L) fun i hi =>
    split_charge μ (cross i hi) (a i) cut he hd (hu i hi) (hv i hi) (use i hi)
  simp only [← mul_sum,sum_add_distrib,zero,add_zero,qr_total μ L A B u v pair] at g
  linarith only [g]

/-- Two signed layers per positive depth in the unshifted coincidence
budget D. Both global cancellations and every smallness premise are
visible, and no estimate on a layer with zero retained weight is needed. -/
theorem lower (cut : Works C δ ε) (he : 0 < ε) (hd : 0 ≤ δ)
    (hu : ∀ i ∈ L, 0 ≤ u i) (hv : ∀ i ∈ L, 0 ≤ v i)
    (cross : ∀ i ∈ L, Cross (A i) (B i))
    (use : ∀ i ∈ L, 0 < u i → Bounds μ (A i) (B i) C ∧ incidence μ (B i) ≤ 1/2 ∧
      0 ≤ r i ∧ (r i ≤ ε → Check μ (A i) (B i) ε ∧ Check μ (B i) (A i) ε))
    (zero : (∑ i ∈ L, (u i+v i)*μ.avg (T (A i) (B i))) = 0)
    (pair : (∑ i ∈ L, (u i+v i)*μ.avg (qr (A i) (B i))) = 0)
    {D S : ℝ}
    (norm : (∑ i ∈ L, (u i+v i)*incidence μ (B i)) = S)
    (scale : (∑ i ∈ L, (u i+v i)*μ.mass (both (A i) (B i))) ≤ 2*D)
    (width : δ*(∑ i ∈ L, u i) ≤ S/8)
    (tests : (∑ i ∈ L, u i*r i) ≤ ε*S/8)
    (rest : (∑ i ∈ L, v i*μ.avg (J (A i) (B i) (a i))) ≤ S/8) :
    ε/32 * S ≤ D := by
  have g := bill μ L A B a u v r cut he hd hu hv cross use zero pair
  rw [norm] at g
  linarith only [g,scale,tests,mul_le_mul_of_nonneg_left width he.le,
    mul_le_mul_of_nonneg_left rest he.le]

theorem constants (hc : 1 ≤ C) {M : ℝ} (hm : 0 < M) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ Works C δ ε ∧
      ∀ U S : ℝ, U ≤ M*S → δ*U ≤ S/8 := by
  have hd : 0 < 1/(8*M) := by positivity
  obtain ⟨ε,he,h⟩ := finite hc hd
  refine ⟨_,ε,hd,he,h,?_⟩
  intro U S u
  apply le_trans (mul_le_mul_of_nonneg_left u hd.le)
  exact le_of_eq (by field_simp)

end
end Erdos104.D3

#print axioms Erdos104.D3.lower
