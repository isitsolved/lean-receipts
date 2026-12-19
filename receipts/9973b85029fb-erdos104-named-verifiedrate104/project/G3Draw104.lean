import G3Trap104

/-! Independent sampling with replacement. Uniform one-coordinate bounds
avoid conditioning the law of subsequent labels on earlier rows. -/

namespace Erdos104.Sampling
open Finset Matrix UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.Chords
open scoped Classical
noncomputable section

structure Law (X : Type) [Fintype X] where
  wt : X → ℝ
  nn : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1

namespace Law
variable {X S J : Type} [Fintype X] [Fintype S] [DecidableEq S] (μ : Law X)

def mass (P : X → Prop) : ℝ := ∑ x, if P x then μ.wt x else 0

def density (ω : S → X) := ∏ i, μ.wt (ω i)

def iid (S : Type) [Fintype S] [DecidableEq S] : Law (S → X) where
  wt := μ.density
  nn ω := prod_nonneg fun _ _ => μ.nn _
  total := by
    simpa only [density,μ.total,prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : S => X) (fun _ x => μ.wt x)).symm

theorem mass_nonneg (P : X → Prop) : 0 ≤ μ.mass P := by
  exact sum_nonneg fun x _ => by split; exact μ.nn _; exact le_rfl

theorem mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : μ.mass P ≤ μ.mass Q := by
  apply sum_le_sum
  intro x _
  by_cases p : P x
  · simp [p,h x p]
  · simp only [if_neg p]
    split
    · exact μ.nn _
    · exact le_rfl

theorem full : μ.mass (fun _ => True) = 1 := by simp [mass,μ.total]

theorem mass_le_one (P : X → Prop) : μ.mass P ≤ 1 :=
  (μ.mono fun _ _ => trivial).trans μ.full.le

theorem union (P Q : X → Prop) :
    μ.mass (fun x => P x ∨ Q x) ≤ μ.mass P + μ.mass Q := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases p : P x <;> by_cases q : Q x <;> simp [p,q,μ.nn x]

theorem any [Fintype J] (P : J → X → Prop) :
    μ.mass (fun x => ∃ j, P j x) ≤ ∑ j, μ.mass (P j) := by
  unfold mass
  rw [sum_comm (s := univ) (t := univ) (f := fun j x => if P j x then μ.wt x else 0)]
  apply sum_le_sum
  intro x _
  have nn : ∀ j ∈ (univ : Finset J), 0 ≤ if P j x then μ.wt x else 0 := by
    intro j _
    split
    · exact μ.nn _
    · exact le_rfl
  split
  · next h =>
      obtain ⟨j,hj⟩ := h
      simpa only [if_pos hj] using single_le_sum nn (mem_univ j)
  · exact sum_nonneg nn

theorem singleton (x : X) : μ.mass (fun y => y=x) = μ.wt x := by
  simp [mass]

theorem atom_cap {m : ℝ} (small : ∀ x, μ.wt x ≤ m) (P : X → Prop)
    {n : ℕ} (h : AtMost P n) : μ.mass P ≤ (n:ℝ)*m := by
  obtain ⟨e,he⟩ := h
  have card : Fintype.card (Subtype P) ≤ n := by
    simpa using Fintype.card_le_of_injective e he
  have hp : 0 ≤ m := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra! h'
      have := μ.total
      simp at this
    exact (μ.nn x).trans (small x)
  calc
    _ = ∑ x : Subtype P, μ.wt x := by
      simp only [mass,← sum_filter]
      exact sum_subtype _ (fun x => by simp) μ.wt
    _ ≤ ∑ _ : Subtype P, m := sum_le_sum fun x _ => small x
    _ = (Fintype.card (Subtype P):ℝ)*m := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) hp

def exchange (i : S) : ((S → X) × X) ≃ ((S → X) × X) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem swap (i : S) (ω : S → X) (x : X) :
    μ.density ω * μ.wt x =
      μ.density (Function.update ω i x) * μ.wt (ω i) := by
  unfold density
  rw [← prod_erase_mul univ _ (mem_univ i),
    ← prod_erase_mul univ (fun j => μ.wt (Function.update ω i x j)) (mem_univ i),
    Function.update_self,mul_right_comm]
  have eq : (∏ j ∈ univ.erase i, μ.wt (Function.update ω i x j)) =
      ∏ j ∈ univ.erase i, μ.wt (ω j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq]

theorem resample (i : S) (g : (S → X) → ℝ) :
    (∑ ω, μ.density ω * g ω) =
    ∑ ω, μ.density ω * ∑ x, μ.wt x * g (Function.update ω i x) := by
  let f := fun z : (S → X) × X => μ.density z.1 * (μ.wt z.2 * g z.1)
  let h := fun z : (S → X) × X =>
    μ.density z.1 * (μ.wt z.2 * g (Function.update z.1 i z.2))
  have a : ∑ z, f z = ∑ z, h z := by
    apply Fintype.sum_equiv (exchange i)
    rintro ⟨ω,x⟩
    simp only [f,h,exchange,Equiv.coe_fn_mk,Function.update_idem,Function.update_eq_self,
      ← mul_assoc,μ.swap i ω x]
  simpa only [Fintype.sum_prod_type,f,h,← mul_sum,← sum_mul,μ.total,one_mul] using a

theorem by_fiber (i : S) (P : (S → X) → Prop) {m : ℝ}
    (h : ∀ ω, μ.mass (fun x => P (Function.update ω i x)) ≤ m) :
    (μ.iid S).mass P ≤ m := by
  let g := fun ω => if P ω then (1:ℝ) else 0
  have e : (μ.iid S).mass P = ∑ ω, μ.density ω * g ω := by
    simp only [mass,iid,g,mul_ite,mul_one,mul_zero]
  rw [e,μ.resample i g]
  calc
    _ ≤ ∑ ω, μ.density ω * m := by
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ ((μ.iid S).nn ω)
      simpa only [g,mul_ite,mul_one,mul_zero,mass] using h ω
    _ = m := by
      rw [← sum_mul]
      exact congrArg (fun a => a*m) (μ.iid S).total |>.trans (one_mul _)

theorem cap_nn {m : ℝ} (small : ∀ x, μ.wt x ≤ m) : 0 ≤ m := by
  obtain ⟨x⟩ : Nonempty X := by
    by_contra! h
    have := μ.total
    simp at this
  exact (μ.nn x).trans (small x)

theorem collisions (S : Type) [Fintype S] [DecidableEq S] {m : ℝ}
    (small : ∀ x, μ.wt x ≤ m) :
    (μ.iid S).mass (fun ω => ¬ Function.Injective ω) ≤ (Fintype.card S:ℝ)^2*m := by
  let bad := fun (j : S × S) (ω : S → X) => j.1 ≠ j.2 ∧ ω j.1 = ω j.2
  have hh : ∀ j, (μ.iid S).mass (bad j) ≤ m := by
    intro j
    apply μ.by_fiber j.1
    intro ω
    apply le_trans _ ((μ.singleton (ω j.2)).le.trans (small _))
    apply μ.mono
    intro x hx
    simpa only [Function.update_self,Function.update_of_ne hx.1.symm] using hx.2
  calc
    _ ≤ (μ.iid S).mass (fun ω => ∃ j, bad j ω) := by
      apply (μ.iid S).mono
      intro ω h
      by_contra! no
      exact h (fun {i j} eq => by_contra (fun ne => no (i,j) ⟨ne,eq⟩))
    _ ≤ ∑ j, (μ.iid S).mass (bad j) := (μ.iid S).any bad
    _ ≤ ∑ _ : S × S, m := sum_le_sum fun j _ => hh j
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,sq]

end Law

abbrev Slots (D : Type) := (D × D) ⊕ D ⊕ D

variable {F D X : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype X]

def pts (z : X → Pt F) (ω : Slots D → X) (i : D × D) := z (ω (.inl i))
def xa (z : X → Pt F) (ω : Slots D → X) (u : D) := (z (ω (.inr (.inl u)))).1
def ya (z : X → Pt F) (ω : Slots D → X) (u : D) := (z (ω (.inr (.inr u)))).2

def regular (z : X → Pt F) (ω : Slots D → X) : Prop :=
  Function.Injective ω ∧ (cleared (xa z ω) (ya z ω) (pts z ω)).det ≠ 0

def Anchors (z : X → Pt F) (ω : Slots D → X) : Prop :=
  Function.Injective (xa z ω) ∧ Function.Injective (ya z ω)

def badRow (z : X → Pt F) (i : D × D) (ω : Slots D → X) : Prop :=
  Anchors z ω ∧ dependent (cleared (xa z ω) (ya z ω) (pts z ω)) i

theorem badRow_cap (μ : Law X) (z : X → Pt F)
    {t : ℝ} (tn : 0 ≤ t)
    (thin : ∀ G, Plane (degree D) G → (∃ p, G p ≠ 0) →
      μ.mass (fun x => G (z x)=0) ≤ t)
    (i : D × D) : (μ.iid (Slots D)).mass (badRow z i) ≤ t := by
  apply μ.by_fiber (.inl i)
  intro ω
  let v := fun x => Function.update ω (Sum.inl i) x
  have ex : ∀ x, xa z (v x) = xa z ω := fun x => by funext j; simp [xa,v]
  have ey : ∀ x, ya z (v x) = ya z ω := fun x => by funext j; simp [ya,v]
  by_cases h : Anchors z ω
  · obtain ⟨G,hG,hN,hdep⟩ := trap h.1 h.2 (pts z ω) i
    apply le_trans _ (thin G hG hN)
    apply μ.mono
    intro x hx
    have b : dependent (cleared (xa z ω) (ya z ω) (pts z (v x))) i := by
      rw [← ex x,← ey x]
      exact hx.2
    have same : ∀ j, j ≠ i → pts z (v x) j = pts z ω j := by
      intro j hj
      simp [pts,v,hj]
    simpa only [pts,v,Function.update_self] using hdep _ same b
  · have no : ∀ x, ¬ badRow z i (v x) := by
      intro x hx
      apply h
      unfold Anchors
      rw [← ex x,← ey x]
      exact hx.1
    change μ.mass (fun x => badRow z i (v x)) ≤ t
    simpa only [Law.mass,if_neg (no _),sum_const_zero] using tn

def separated (z : X → Pt F) : Prop :=
  Function.Injective (fun x => (z x).1) ∧ Function.Injective (fun x => (z x).2)

omit [Fintype X] [Field F] in
theorem separated_real [Lean.Grind.Field F] (S : RealSlice F) (z : X → Pt F)
    (inj : Function.Injective z) (real : ∀ x, (z x).2 = S.star (z x).1) :
    separated z := by
  have h : Function.Injective (fun x => (z x).1) := by
    intro x y e
    apply inj
    exact Prod.ext e ((real x).trans ((congrArg S.star e).trans (real y).symm))
  refine ⟨h,?_⟩
  intro x y e
  apply h
  have ee := congrArg S.star ((real x).symm.trans (e.trans (real y)))
  simpa only [S.twice] using ee

omit [Field F] [Fintype X] [Fintype D] [DecidableEq D] in
theorem separated.anchors {z : X → Pt F} (sep : separated z)
    {ω : Slots D → X} (inj : Function.Injective ω) : Anchors z ω := by
  exact ⟨fun {_ _} e => Sum.inl.inj (Sum.inr.inj (inj (sep.1 e))),
    fun {_ _} e => Sum.inr.inj (Sum.inr.inj (inj (sep.2 e)))⟩

/-- Product-law upper bound on collisions or determinant failure.
It suffices that every nonzero plane section of degree 2(d−1)
meets at most n labels of the physical role. -/
theorem failure (μ : Law X) (z : X → Pt F) (sep : separated z)
    {m : ℝ} (small : ∀ x, μ.wt x ≤ m) {n : ℕ}
    (thin : ∀ G, Plane (degree D) G → (∃ p, G p ≠ 0) →
      AtMost (fun x => G (z x)=0) n) :
    (μ.iid (Slots D)).mass (fun ω => ¬ regular z ω) ≤
      ((Fintype.card D:ℝ)^2 + 2*Fintype.card D)^2*m +
        (Fintype.card D:ℝ)^2*n*m := by
  let ν := μ.iid (Slots D)
  let coll := fun ω : Slots D → X => ¬ Function.Injective ω
  let b := fun ω => ∃ i : D × D, badRow z i ω
  have h : ν.mass (fun ω => ¬ regular z ω) ≤ ν.mass (fun ω => coll ω ∨ b ω) := by
    apply ν.mono
    intro ω hh
    by_cases q : Function.Injective ω
    · have e : (cleared (xa z ω) (ya z ω) (pts z ω)).det = 0 :=
        by_contra fun hd => hh ⟨q,hd⟩
      obtain ⟨i,hi⟩ := dependent_row e
      exact Or.inr ⟨i,sep.anchors q,hi⟩
    · exact Or.inl q
  have r : ν.mass b ≤ ∑ _ : D × D, (n:ℝ)*m := by
    apply (ν.any (badRow z)).trans
    apply sum_le_sum
    intro i _
    exact badRow_cap μ z (mul_nonneg (Nat.cast_nonneg _) (μ.cap_nn small))
      (fun G hG hN => μ.atom_cap small _ (thin G hG hN)) i
  apply (h.trans (ν.union coll b)).trans
  apply (add_le_add (μ.collisions (Slots D) small) r).trans
  simp only [Slots,Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul,
    sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

section Lift
variable {K : Type} [Field K] {R : Subring K}

def liftPts (R : Subring K) (z : X → Pt R) (i : X) : Pt K := ((z i).1,(z i).2)
def evalPts (ev : R →+* F) (z : X → Pt R) (i : X) := (ev (z i).1,ev (z i).2)

omit [Fintype X] in
theorem regular.nonzero {ev : R →+* F} {z : X → Pt R} {ω : Slots D → X}
    (h : regular (evalPts ev z) ω) (sep : separated (evalPts ev z)) :
    (raw (xa (liftPts R z) ω) (ya (liftPts R z) ω) (pts (liftPts R z) ω)).det ≠ 0 := by
  refine specialize ev (xa z ω) (ya z ω) (pts z ω) ?_ ?_ h.2
  · intro i u eq
    cases (h.1 (sep.1 (a₁:=ω (.inl i)) (a₂:=ω (.inr (.inl u))) eq))
  · intro i u eq
    cases (h.1 (sep.2 (a₁:=ω (.inl i)) (a₂:=ω (.inr (.inr u))) eq))

end Lift
end
end Erdos104.Sampling
