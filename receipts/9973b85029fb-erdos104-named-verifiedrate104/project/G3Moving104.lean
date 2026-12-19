import G3Width104

/-! G3 §7. A fixed finite collection of weighted tests at one place.
The required interval bound is only for jumps of the selected size ℓ,
not a density domination for all measurable subsets. -/

namespace Erdos104.Sampling
open Finset OrderDet
open scoped Classical
noncomputable section

variable {K X T : Type} [Field K] [Fintype X]

namespace Law

variable (μ : Law X) {A B U V : X → Prop}

theorem diff (sub : ∀ i, A i → U i) :
    μ.mass (fun i => U i ∧ ¬A i) = μ.mass U - μ.mass A := by
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : A i
  · simp [a,sub i a]
  · simp [a]

theorem intersection_growth (h : ∀ i, A i → U i) (k : ∀ i, B i → V i) :
    μ.mass (fun i => U i ∧ V i) ≤ μ.mass (fun i => A i ∧ B i) +
      (μ.mass U - μ.mass A) + (μ.mass V - μ.mass B) := by
  rw [← μ.diff h,← μ.diff k]
  apply le_trans _ ((μ.union _ _).trans (add_le_add_left (μ.union _ _) _))
  apply μ.mono
  rintro i ⟨u,v⟩
  by_cases a : A i
  · by_cases b : B i
    · exact Or.inl (Or.inl ⟨a,b⟩)
    · exact Or.inr ⟨v,b⟩
  · exact Or.inl (Or.inr ⟨u,a⟩)

theorem product_growth (h : ∀ i, A i → U i) (k : ∀ i, B i → V i) :
    μ.mass U * μ.mass V ≤ μ.mass A * μ.mass B +
      (μ.mass U - μ.mass A) + (μ.mass V - μ.mass B) := by
  have ha := mul_le_of_le_one_right (sub_nonneg.mpr (μ.mono h)) (μ.mass_le_one V)
  have hb := mul_le_of_le_one_left (sub_nonneg.mpr (μ.mono k)) (μ.mass_le_one A)
  linarith only [ha,hb]

theorem heavy {δ : ℝ}
    (bad : δ < |μ.mass (fun i => A i ∧ B i) - μ.mass A * μ.mass B|) :
    δ < μ.mass A ∧ δ < μ.mass B := by
  have ab : μ.mass (fun i => A i ∧ B i) ≤ μ.mass A := μ.mono fun _ h => h.1
  have ba : μ.mass (fun i => A i ∧ B i) ≤ μ.mass B := μ.mono fun _ h => h.2
  have nn := mul_nonneg (μ.mass_nonneg A) (μ.mass_nonneg B)
  have hu := mul_le_of_le_one_right (μ.mass_nonneg A) (μ.mass_le_one B)
  have hv := mul_le_of_le_one_left (μ.mass_nonneg B) (μ.mass_le_one A)
  have nn' := μ.mass_nonneg (fun i => A i ∧ B i)
  rcases lt_abs.mp bad with h|h <;> constructor <;> linarith only [ab,ba,nn,hu,hv,nn',h]

theorem bump (h : ∀ i, A i → U i) (k : ∀ i, B i → V i)
    {δ : ℝ} (pos : 0 < δ)
    (bad : δ < |μ.mass (fun i => A i ∧ B i) - μ.mass A * μ.mass B|)
    (no : ¬ (μ.mass U*μ.mass V + δ/2 ≤ μ.mass (fun i => A i ∧ B i) ∨
      μ.mass (fun i => U i ∧ V i) + δ/2 ≤ μ.mass A*μ.mass B)) :
    δ/10 ≤ μ.mass U - μ.mass A ∨ δ/10 ≤ μ.mass V - μ.mass B := by
  by_contra! nh
  apply no
  rcases lt_abs.mp bad with p|p
  · left
    linarith only [p,pos,nh,μ.product_growth h k]
  · right
    linarith only [p,pos,nh,μ.intersection_growth h k]

def yes2 (A B : X → Prop) (i j : X) : ℝ := if A i ∧ B j then 1 else 0

theorem box (A B : X → Prop) :
    μ.avg (fun i => μ.avg (fun j => yes2 A B i j)) =
      μ.mass A * μ.mass B := by
  unfold yes2
  have h : ∀ i, μ.avg (fun j => if A i ∧ B j then 1 else 0) =
      μ.mass B * yes A i := by
    intro i
    by_cases a : A i
    · simp only [a,true_and,yes,if_true,mul_one]
      exact μ.avg_yes B
    · simp [yes,a,avg_const]
  simp only [h,avg_smul,avg_yes]
  ring

end Law

def jump (v : LocalOrder K) (f : X → K) (s ℓ : ℝ) (i j : X) :=
  v.inside (s-ℓ) (f i-f j) ∧ ¬ v.inside s (f i-f j)

def jumps (μ : Law X) (v : LocalOrder K) (f : X → K) (s ℓ : ℝ) :=
  μ.avg (fun i => μ.avg (fun j => if jump v f s ℓ i j then 1 else 0))

def atypical (μ : Law X) (v : LocalOrder K) (f g : X → K) (s r δ : ℝ) : Prop :=
  ∃ a b : K,
    let A := disk v (fun i => f i-a) s
    let B := disk v (fun i => g i-b) r
    δ < |μ.mass (fun i => A i ∧ B i) - μ.mass A * μ.mass B|

theorem jumps_nn (μ : Law X) (v : LocalOrder K) (f : X → K) (s ℓ : ℝ) :
    0 ≤ jumps μ v f s ℓ := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (μ.nn i)
  apply sum_nonneg
  intro j _
  apply mul_nonneg (μ.nn j)
  dsimp only
  split <;> norm_num

theorem jumps_lower (μ : Law X) (v : LocalOrder K) (f : X → K) (s ℓ : ℝ)
    (hl : 0 ≤ ℓ) (a : K) :
    let A := disk v (fun i => f i-a) s
    let U := disk v (fun i => f i-a) (s-ℓ)
    2*μ.mass A*(μ.mass U - μ.mass A) ≤ jumps μ v f s ℓ := by
  intro A U
  let B := fun i => U i ∧ ¬A i
  have sub : ∀ i, A i → U i := fun _ => inside_mono (sub_le_self _ hl)
  have off : ∀ i j, A i → B j → jump v f s ℓ i j := by
    intro i j hi hj
    have p : v.inside (s-ℓ) (f i-a) := sub i hi
    have q : v.inside (s-ℓ) (f j-a) := hj.1
    constructor
    · simpa only [sub_sub_sub_cancel_right] using inside_sub p q
    · intro h
      apply hj.2
      have hh := inside_sub (show v.inside s (f i-a) from hi) h
      rwa [sub_sub_sub_cancel_left] at hh
  have lim : ∀ i j, Law.yes2 A B i j + Law.yes2 B A i j ≤ if jump v f s ℓ i j then 1 else 0 := by
    intro i j
    unfold Law.yes2
    split
    · next h =>
        rw [if_neg (show ¬ (B i ∧ A j) from fun h' => h'.1.2 h.1),
          if_pos (off i j h.1 h.2),add_zero]
    · split
      · next h =>
          have h' := off j i h.2 h.1
          unfold jump at h'
          rw [← neg_sub (f i),inside_neg,inside_neg] at h'
          rw [if_pos (show jump v f s ℓ i j from h'),zero_add]
      · split <;> norm_num
  have h := μ.avg_mono (fun i => μ.avg_mono (fun j => lim i j))
  simp only [Law.avg_add] at h
  have eq : μ.mass B = μ.mass U - μ.mass A := μ.diff sub
  apply le_trans _ h
  rw [μ.box A B,μ.box B A,eq]
  linarith

theorem jump_large (μ : Law X) (v : LocalOrder K) (f : X → K) (s ℓ : ℝ)
    (hl : 0 ≤ ℓ) (a : K) {δ : ℝ} (pos : 0 < δ) :
    let A := disk v (fun i => f i-a) s
    let U := disk v (fun i => f i-a) (s-ℓ)
    δ < μ.mass A → δ/10 ≤ μ.mass U - μ.mass A → δ^2/5 ≤ jumps μ v f s ℓ := by
  intro A U heavy h
  have hm := mul_le_mul heavy.le h (by positivity) (μ.mass_nonneg A)
  have h' : 2*μ.mass A*(μ.mass U-μ.mass A) ≤ jumps μ v f s ℓ :=
    jumps_lower μ v f s ℓ hl a
  linarith only [hm,h']

theorem pointwise (μ : Law X) (v : LocalOrder K) (f g : X → K) (s r : ℝ)
    {δ ℓ : ℝ} (pos : 0 < δ) (bd : BddAbove (lengths μ (δ/2) v f g))
    (strict : width μ (δ/2) v f g < ℓ) :
    (if atypical μ v f g s r δ then δ^2/5 else 0) ≤
      jumps μ v f s ℓ + jumps μ v g r ℓ := by
  have h0 : 0 ≤ width μ (δ/2) v f g :=
    le_csSup bd (show 0 ∈ lengths μ (δ/2) v f g from Or.inl rfl)
  have hl := h0.trans_lt strict
  split
  · next h =>
      obtain ⟨a,b,h⟩ := h
      let A := disk v (fun i => f i-a) s
      let B := disk v (fun i => g i-b) r
      let U := disk v (fun i => f i-a) (s-ℓ)
      let V := disk v (fun i => g i-b) (r-ℓ)
      have bad : δ < |μ.mass (fun i => A i ∧ B i) - μ.mass A * μ.mass B| := h
      have ha : ∀ i, A i → U i := fun _ => inside_mono (sub_le_self _ hl.le)
      have hb : ∀ i, B i → V i := fun _ => inside_mono (sub_le_self _ hl.le)
      have no : ¬ (μ.mass U*μ.mass V + (δ/2) ≤ μ.mass (fun i => A i ∧ B i) ∨
          μ.mass (fun i => U i ∧ V i) + (δ/2) ≤ μ.mass A*μ.mass B) :=
        fun hg => (not_le.mpr strict) (le_csSup bd (two_slacks μ v f g a b hl
          (sub_add_cancel s ℓ).le (sub_add_cancel r ℓ).le hg))
      rcases μ.bump ha hb pos bad no with h'|h'
      · exact le_add_of_le_of_nonneg (jump_large μ v f s ℓ hl.le a pos (μ.heavy bad).1 h')
          (jumps_nn _ _ _ _ _)
      · exact le_add_of_nonneg_of_le (jumps_nn _ _ _ _ _)
          (jump_large μ v g r ℓ hl.le b pos (μ.heavy bad).2 h')
  · exact add_nonneg (jumps_nn _ _ _ _ _) (jumps_nn _ _ _ _ _)

/-- Only the intervals of length ℓ whose left endpoints are finite
order jumps of actual pairs are tested. Endpoints are [q,q+ℓ). -/
def Spread (L : Finset T) (wt s : T → ℝ) (v : LocalOrder K) (f : X → K) (ℓ B : ℝ) : Prop :=
  ∀ i j, f i ≠ f j →
    let q := ((v.ord (f i-f j)):ℝ)
    (∑ k ∈ L, if q ≤ s k ∧ s k < q+ℓ then wt k else 0) ≤ B

omit [Fintype X] in
theorem jump_iff (v : LocalOrder K) (f : X → K) (i j : X) (s ℓ : ℝ) (h : f i ≠ f j) :
    let q := ((v.ord (f i-f j)):ℝ)
    jump v f s ℓ i j ↔ q ≤ s ∧ s < q+ℓ := by
  simp only [jump,LocalOrder.inside,sub_ne_zero.mpr h,false_or,not_lt]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem jump_budget (μ : Law X) (v : LocalOrder K) (f : X → K)
    (L : Finset T) (wt s : T → ℝ) {ℓ B : ℝ} (hn : 0 ≤ B)
    (spread : Spread L wt s v f ℓ B) :
    (∑ k ∈ L, wt k * jumps μ v f (s k) ℓ) ≤ B := by
  have lim (i j : X) : (∑ k ∈ L, wt k *
      (if jump v f (s k) ℓ i j then 1 else 0)) ≤ B := by
    by_cases eq : f i = f j
    · simpa [jump,LocalOrder.inside,eq] using hn
    · simpa only [jump_iff _ _ _ _ _ _ eq,mul_ite,mul_one,mul_zero] using spread i j eq
  simp only [jumps,← Law.avg_smul,← Law.avg_sum]
  refine le_trans (μ.avg_mono fun i => μ.avg_mono fun j => lim i j) ?_
  simp [Law.avg_const]

def badTotal (μ : Law X) (v : LocalOrder K) (f g : X → K)
    (L : Finset T) (wt s r : T → ℝ) (δ : ℝ) :=
  ∑ k ∈ L, if atypical μ v f g (s k) (r k) δ then wt k else 0

theorem moving (μ : Law X) (v : LocalOrder K) (f g : X → K)
    (L : Finset T) (wt s r : T → ℝ) (hwt : ∀ k ∈ L, 0 ≤ wt k)
    {δ ℓ B C : ℝ} (pos : 0 < δ) (bd : BddAbove (lengths μ (δ/2) v f g))
    (strict : width μ (δ/2) v f g < ℓ)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hs : Spread L wt s v f ℓ B) (hr : Spread L wt r v g ℓ C) :
    δ^2 * badTotal μ v f g L wt s r δ ≤ 5*(B + C) := by
  have h : (δ^2/5) * badTotal μ v f g L wt s r δ ≤ B+C := by
    apply le_trans _ (add_le_add (jump_budget μ v f L wt s hb hs)
      (jump_budget μ v g L wt r hc hr))
    rw [badTotal,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    rw [← mul_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pointwise μ v f g (s k) (r k) pos bd strict) (hwt k hk))
    split <;> exact le_of_eq (by ring)
  linarith only [h]

theorem outside_exact (μ : Law X) {M δ : ℝ} (cap : ∀ i, μ.wt i ≤ M) (large : M ≤ δ)
    {v : LocalOrder K} {f : X → K} (inj : Function.Injective f)
    (unit : ∀ i j, i ≠ j → v.ord (f i-f j) = 0)
    (g : X → K) (s r : ℝ) : ¬atypical μ v f g s r δ := by
  rintro ⟨a,b,h⟩
  let A := disk v (fun i => f i-a) s
  let B := disk v (fun i => g i-b) r
  change δ < |μ.mass (fun i => A i ∧ B i) - μ.mass A * μ.mass B| at h
  rcases small_or_full μ cap inj unit a s with hs|hs
  · exact (not_lt_of_ge (hs.trans large)) (μ.heavy h).1
  · have ha : ∀ i, A i := hs
    have aa : μ.mass A = 1 := le_antisymm (μ.mass_le_one _)
      (μ.full.ge.trans (μ.mono fun i _ => ha i))
    have eq : (fun i => A i ∧ B i) = B := by funext i; simp [ha i]
    rw [eq,aa,one_mul,sub_self,abs_zero] at h
    exact (not_lt_of_ge ((μ.cap_nn cap).trans large)) h

end
end Erdos104.Sampling
