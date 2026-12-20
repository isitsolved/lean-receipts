import E19.Ordered

/-!
# Redistributing two spectral increments

A convex property of two-coordinate vectors with entries s and t also
holds for any nonnegative vector with the same sum and maximum at most s.
We transfer mass in both directions until one of the two entries reaches
an endpoint. This is the two-coordinate case of majorization.
-/
noncomputable section
namespace E19.Redistribute
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s t : ℝ}

def pair (i j : ι) (s t : ℝ) (k : ι) :=
  (if k = i then s else 0) + if k = j then t else 0

def between (s : ℝ) (x : ι → ℝ) := Finset.univ.filter fun i => 0 < x i ∧ x i < s

def shift (x : ι → ℝ) (i j : ι) (a : ℝ) (k : ι) :=
  x k + (if k = i then a else 0) - if k = j then a else 0

theorem move {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ s)
    {i j : ι} (hij : i ≠ j) (hi : i ∈ between s x) (hj : j ∈ between s x) :
    ∃ a : ℝ, 0 < a ∧ (∀ k, 0 ≤ shift x i j a k ∧ shift x i j a k ≤ s) ∧
      (∑ k, shift x i j a k) = ∑ k, x k ∧
      (between s (shift x i j a)).card < (between s x).card := by
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  let a := min (s-x i) (x j)
  have ha : 0 < a := lt_min (sub_pos.mpr hi'.2) hj'.1
  have h₁ : a ≤ s-x i := min_le_left _ _
  have h₂ : a ≤ x j := min_le_right _ _
  have hleft : shift x i j a i = x i + a := by simp [shift,hij]
  have hright : shift x i j a j = x j - a := by simp [shift,hij.symm]
  refine ⟨a,ha,?_,?_,Finset.card_lt_card ?_⟩
  · intro k
    by_cases h : k = i
    · rw [h,hleft]
      constructor <;> linarith
    by_cases g : k = j
    · rw [g,hright]
      constructor <;> linarith
    simpa [shift,h,g] using hx k
  · simp only [shift, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Fintype.sum_ite_eq', add_sub_cancel_right]
  have hsub : between s (shift x i j a) ⊆ between s x := by
    intro k hk
    by_cases h : k = i
    · exact h.symm ▸ hi
    by_cases g : k = j
    · exact g.symm ▸ hj
    simpa [between,shift,h,g] using hk
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  rcases le_total (s-x i) (x j) with e|e
  · refine ⟨i,hi,?_⟩
    rw [between, Finset.mem_filter, hleft, show a = s-x i from min_eq_left e]
    intro h
    linarith [h.2.2]
  · refine ⟨j,hj,?_⟩
    rw [between, Finset.mem_filter, hright, show a = x j from min_eq_right e]
    simp

omit [Fintype ι] in
theorem mix (x : ι → ℝ) (i j : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x = (b/(a+b)) • shift x i j a + (a/(a+b)) • shift x j i b := by
  funext k
  have hp : 0 < a+b := by positivity
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift]
  split_ifs <;> field_simp <;> ring

variable [Nontrivial ι]

theorem extreme {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ s)
    (hsum : ∑ i, x i = s+t) (ht : 0 ≤ t) (hst : t ≤ s)
    (h : ∀ i ∈ between s x, ∀ j ∈ between s x, i = j) :
    ∃ i j, i ≠ j ∧ x = pair i j s t := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hne : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,by simp [hj]⟩
  obtain ⟨j,hj,hnext⟩ := Finset.exists_max_image _ x hne
  have hji := (Finset.mem_erase.mp hj).1
  have hs := Finset.sum_erase_add _ x hi
  have hr := Finset.sum_erase_add _ x hj
  have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, x k :=
    Finset.sum_nonneg fun k _ => (hx k).1
  have hi' : x i = s := by
    by_contra he
    have hil := lt_of_le_of_ne (hx i).2 he
    have hjp : 0 < x j := by
      by_contra! e
      have hh := Finset.sum_nonpos (s := Finset.univ.erase i) (f := x)
        fun k hk => (hnext k hk).trans e
      linarith
    have hle := hmax j (Finset.mem_univ _)
    exact hji (h j (by simp [between,hjp,hle.trans_lt hil]) i
      (by simp [between,hjp.trans_le hle,hil]))
  have hz (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : x k = 0 := by
    have hm : k ∈ (Finset.univ.erase i).erase j := by simp [hki,hkj]
    have hk := Finset.single_le_sum (f := x) (fun l _ => (hx l).1) hm
    have hle := hnext k (Finset.mem_erase.mp hm).2
    by_contra e
    have hkp := lt_of_le_of_ne (hx k).1 (Ne.symm e)
    have hjl : x j < s := by linarith
    exact hkj (h k (by simp [between,hkp,hle.trans_lt hjl]) j
      (by simp [between,hkp.trans_le hle,hjl]))
  have hzero : ∑ k ∈ (Finset.univ.erase i).erase j, x k = 0 :=
    Finset.sum_eq_zero fun k hk => hz k (Finset.mem_erase.mp
      (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  have hj' : x j = t := by linarith
  refine ⟨i,j,hji.symm,?_⟩
  funext k
  by_cases hki : k = i
  · simp [hki,pair,hji.symm,hi']
  by_cases hkj : k = j
  · simp [hkj,pair,hji,hj']
  simp [pair,hki,hkj,hz k hki hkj]

/-- Convex interpolation extends a result on two spikes to all vectors
of the same total mass whose individual entries do not exceed s. -/
theorem convex (P : (ι → ℝ) → Prop)
    (hc : ∀ {x y : ι → ℝ} {a b : ℝ}, P x → P y → 0 ≤ a → 0 ≤ b → a+b=1 →
      P (a • x+b • y))
    (ht : 0 ≤ t) (hst : t ≤ s) (hp : ∀ i j : ι, i ≠ j → P (pair i j s t))
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ s) (hsum : ∑ i, x i = s+t) :
    P x := by
  suffices ∀ n : ℕ, ∀ y : ι → ℝ, (between s y).card = n →
      (∀ i, 0 ≤ y i ∧ y i ≤ s) → (∑ i, y i = s+t) → P y from
    this _ x rfl hx hsum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hn hy he
    by_cases h : ∀ i ∈ between s y, ∀ j ∈ between s y, i = j
    · obtain ⟨i,j,hij,rfl⟩ := extreme hy he ht hst h
      exact hp i j hij
    push Not at h
    obtain ⟨i,hi,j,hj,hij⟩ := h
    obtain ⟨a,ha,h₁,h₂,h₃⟩ := move hy hij hi hj
    obtain ⟨b,hb,g₁,g₂,g₃⟩ := move hy hij.symm hj hi
    have hA := ih _ (h₃.trans_eq hn) _ rfl h₁ (h₂.trans he)
    have hB := ih _ (g₃.trans_eq hn) _ rfl g₁ (g₂.trans he)
    rw [mix y i j ha hb]
    apply hc hA hB (by positivity) (by positivity)
    rw [← add_div, add_comm b, div_self (by positivity)]

end E19.Redistribute

/-!
## Clipping an arbitrary two-qutrit spectrum

At any level b between the eighth and third eigenvalues, redistribute
the excess above b. The rest of the spectrum uses the same complement
and interval estimates as in the earlier nine-eigenvalue test.
-/
namespace E19.Ordered
open Matrix Frames Factors Redistribute
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem pair_diag (i j : Fin 9) (s t : ℝ) :
    diag (pair i j s t) = spikes (dir i) (dir j) s t := by
  have entry (k : Fin 9) (u v : Sites) : outer (dir k) (dir k) u v =
      if k = index u ∧ k = index v then 1 else 0 := by
    rw [dir,outer_basis,atom,Matrix.single_apply]
    simp [Equiv.symm_apply_eq]
  ext u v
  simp only [spikes, Matrix.add_apply, Matrix.smul_apply, entry, diag, pair,
    Matrix.diagonal_apply, Complex.real_smul]
  by_cases huv : u=v
  · subst v
    simp [eq_comm,mul_ite]
    split_ifs <;> simp
  · have h (k : Fin 9) : ¬ (k = index u ∧ k = index v) :=
      fun e => huv (index.injective (e.1.symm.trans e.2))
    simp [h,huv]

theorem combine (x y : Fin 9 → ℝ) (a b : ℝ) :
    diag (a • x + b • y) = a • diag x + b • diag y := by
  ext i j
  by_cases e : i = j <;> simp [e,diag,Complex.real_smul]

theorem redistribute {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s)
    {x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ s) (hsum : ∑ i, x i = s+t) :
    ASep ((threshold s t / 2) • (1 : Mat Sites) + diag x) := by
  refine Redistribute.convex
    (fun y => ASep ((threshold s t / 2) • (1 : Mat Sites) + diag y)) ?_ ht hst ?_ hx hsum
  · intro u v a b hu hv ha hb he
    rw [combine]
    have h := (hu.scale ha).add (hv.scale hb)
    rw [smul_add, smul_add b, add_add_add_comm, ← add_smul, he, one_smul] at h
    exact h
  · intro i j hij
    rw [pair_diag]
    exact absolute_threshold (dir_pair hij) ht hst

def excess (d : Fin 9 → ℝ) (b : ℝ) (i : Fin 9) := max (d i-b) 0

def capped (d : Fin 9 → ℝ) : Prop :=
  ∃ b s t : ℝ, d 7 ≤ b ∧ b ≤ d 2 ∧ 0 ≤ t ∧ t ≤ s ∧ d 0-b ≤ s ∧
    (∑ i, excess d b i) = s+t ∧ threshold s t / 2 + (b-d 7) ≤ d 8

theorem clipped_split {d : Fin 9 → ℝ} (hd : Antitone d) {b : ℝ}
    (hl : d 7 ≤ b) (hu : b ≤ d 2) :
    diag d = d 8 • (1 : Mat Sites) + diag (excess d b) +
      (d 7-d 8) • (1 - outer (dir 8) (dir 8)) + diag (middle fun i => min (d i) b) := by
  let y (i : Fin 9) := min (d i) b
  have he : diag d = diag y + diag (excess d b) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [diag, Matrix.diagonal_apply_eq, Matrix.add_apply, ← Complex.ofReal_add,
        Complex.ofReal_inj,y,excess]
      rcases le_total (d (index i)) b with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
    simp [diag,h]
  have h0 : y 0 = b := min_eq_right (hu.trans (hd (by decide)))
  have h1 : y 1 = b := min_eq_right (hu.trans (hd (by decide)))
  have h2 : y 2 = b := min_eq_right hu
  have h7 : y 7 = d 7 := min_eq_left hl
  have h8 : y 8 = d 8 := min_eq_left ((hd (by decide)).trans hl)
  rw [he, split y, h0,h1,h2,h7,h8,spikes,sub_self,zero_smul,zero_add,zero_smul]
  unfold y
  abel

theorem capped_diag {d : Fin 9 → ℝ} (hd : Antitone d) (h : capped d) :
    ASep (diag d) := by
  obtain ⟨b,s,t,hl,hu,ht,hst,hs,he,hb⟩ := h
  have hsp := redistribute ht hst (x := excess d b) (fun i =>
    ⟨le_max_right _ _, max_le ((sub_le_sub (hd (Fin.zero_le i)) (le_refl b)).trans hs) (ht.trans hst)⟩) he
  have hband := interval (d := fun i => min (d i) b)
    (fun _ _ h => min_le_min (hd h) le_rfl)
  rw [min_eq_right hu,min_eq_left hl] at hband
  have hm := Band.absolute hband.1 hband.2 (sub_nonneg.mpr hl)
  have hz := (absolute_complement (dir_unit 8)).scale (sub_nonneg.mpr (hd (by decide : (7 : Fin 9) ≤ 8)))
  have hid := (absolute_one (m := Three) (n := Three)).scale (sub_nonneg.mpr hb)
  rw [clipped_split hd hl hu]
  convert ((hsp.add hz).add hm).add hid using 1
  module

theorem capped_test {ρ : Joint Three Three} (h : ρ.IsHermitian)
    (hc : capped (values h)) : ASep ρ := by
  obtain ⟨U,hu,he⟩ := realized h
  have hs := (capped_diag (descending h) hc).conjugate hu
  rwa [← he] at hs


theorem capped_of_passes {d : Fin 9 → ℝ} (hd : Antitone d) (hc : passes d) :
    capped d := by
  refine ⟨d 2,d 0-d 2,d 1-d 2,hd (by decide),le_rfl,sub_nonneg.mpr (hd (by decide)),
    sub_le_sub (hd (by decide)) le_rfl,le_rfl,?_,hc⟩
  have h (i : Fin 9) (hi : 2 ≤ i) : excess d (d 2) i = 0 :=
    max_eq_right (sub_nonpos.mpr (hd hi))
  have he : excess d (d 2) = Redistribute.pair 0 1 (d 0-d 2) (d 1-d 2) := by
    funext i
    by_cases h0 : i=0
    · subst i
      simp [excess, Redistribute.pair, max_eq_left (sub_nonneg.mpr (hd (by decide : (0 : Fin 9) ≤ 2)))]
    by_cases h1 : i=1
    · subst i
      simp [excess, Redistribute.pair,max_eq_left (sub_nonneg.mpr (hd (by decide : (1 : Fin 9) ≤ 2)))]
    rw [h i (by omega)]
    simp [Redistribute.pair,h0,h1]
  rw [he]
  simp [Redistribute.pair, Finset.sum_add_distrib]

theorem triple_capped {a : ℝ} (ha : 0 < a) :
    let b := a * Real.sqrt 2 / 2
    capped (triple a b) ∧ ¬ passes (triple a b) := by
  let b := a * Real.sqrt 2 / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have h₀ : triple a b 0 = a+(b+b) := by simp [triple]
  have h₁ : triple a b 1 = a+b := by simp +decide [triple]
  have h₂ : triple a b 2 = a+b := by simp +decide [triple]
  have h₇ : triple a b 7 = a := by simp +decide [triple]
  have h₈ : triple a b 8 = a := by simp +decide [triple]
  change capped (triple a b) ∧ ¬ passes (triple a b)
  constructor
  · refine ⟨a,b+b,b+b,h₇.le,by rw [h₂]; linarith,by positivity,le_rfl,
      by rw [h₀]; linarith,?_,?_⟩
    · have he (i : Fin 9) (hi : 2 < i) : excess (triple a b) a i = 0 := by
        simp [excess,triple,not_le_of_gt hi, show i ≠ 0 by omega]
      have hm : excess (triple a b) a = Redistribute.pair 0 1 (b+b) b +
          (fun i => if i = 2 then b else 0) := by
        funext i
        by_cases h0 : i=0
        · subst i
          simp [excess,Redistribute.pair,h₀,max_eq_left (add_nonneg hb hb)]
        by_cases h1 : i=1
        · subst i
          simp [excess,Redistribute.pair,h₁,max_eq_left hb]
        by_cases h2 : i=2
        · subst i
          simp +decide [excess,Redistribute.pair,h₂,max_eq_left hb]
        rw [he i (by omega)]
        simp [Redistribute.pair,h0,h1,h2]
      rw [hm]
      simp [Finset.sum_add_distrib,Redistribute.pair,add_assoc]
    · rw [h₇,h₈,threshold_equal (add_nonneg hb hb)]
      unfold b
      linarith only [congrArg (fun x : ℝ => a*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  · have hr : 4/3 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hg : threshold b 0 = b := by simp [threshold, mul_nonneg (Real.sqrt_nonneg 2) hb]
    rw [passes,h₀,h₁,h₂,h₇,h₈,show a+(b+b)-(a+b)=b by ring,sub_self,hg]
    unfold b
    linarith only [mul_lt_mul_of_pos_left hr ha]

end E19.Ordered

/-!
## The best two weights for any fixed clipping level

The cost increases when the larger of two weights increases and their
sum is fixed. This also identifies the exact limitation of the capped
test on spectra with seven equal trailing entries.
-/
namespace E19.Ordered
open Certificate

theorem line_le (s t : ℝ) : s + Certificate.slope*t ≤ threshold s t := by
  unfold threshold
  split
  · exact le_rfl
  · apply Real.le_sqrt_of_sq_le
    linarith only [tangent s t, mul_nonneg constant.1.le
      (sq_nonneg (s-(3*Real.sqrt 2/2)*t))]

theorem grow_curve {s t u v : ℝ} (hst : t ≤ s) (hsu : s ≤ u) (he : s+t=u+v) :
    Real.sqrt (s^2+t^2+K*(s-t)^2) ≤ Real.sqrt (u^2+v^2+K*(u-v)^2) := by
  apply Real.sqrt_le_sqrt
  have hvt : v ≤ t := by linarith
  have hg := pow_le_pow_left₀ (sub_nonneg.mpr hst) (sub_le_sub hsu hvt) 2
  have hh : (s+t)^2=(u+v)^2 := congrArg (fun x => x^2) he
  linarith only [hh,hg,mul_le_mul_of_nonneg_left hg constant.1.le]

theorem grow_line {s t u v : ℝ} (hsu : s ≤ u) (he : s+t=u+v) :
    s+Certificate.slope*t ≤ threshold u v := by
  apply le_trans _ (line_le u v)
  have hs : 0 ≤ 1-Certificate.slope := by linarith only [improvement.2.2]
  have hvt : v ≤ t := by linarith
  linarith only [he,mul_nonneg hs (sub_nonneg.mpr hvt)]

theorem spread {s t u v : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) (hsu : s ≤ u) (he : s+t=u+v) :
    threshold s t ≤ threshold u v := by
  rw [threshold]
  split
  · exact grow_line hsu he
  next h =>
    by_cases h' : 3*v ≤ Real.sqrt 2*u
    · let r := Real.sqrt 2
      let x := 3*(s+t)/(3+r)
      let y := s+t-x
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hr' : r^2=2 := Real.sq_sqrt (by norm_num)
      have hp : 0 < 3+r := by positivity
      have hx : x*(3+r) = 3*(s+t) := div_mul_cancel₀ _ hp.ne'
      have h₁ : s ≤ x := by
        change ¬ 3*t ≤ r*s at h
        apply le_of_mul_le_mul_right _ hp
        linarith only [h,hx]
      have h₂ : x ≤ u := by
        change 3*v ≤ r*u at h'
        apply le_of_mul_le_mul_right _ hp
        linarith only [hx,h',he]
      have h₃ : x+y=s+t := by unfold y; ring
      have hy : 0 ≤ y := by
        linarith only [hx,h₃,mul_nonneg (ht.trans (hst.trans h₁)) hr]
      have hx' : x-(3*r/2)*y=0 := by
        have he' : 3*y = r*x := by linarith only [hx,h₃]
        linear_combination -r/2 * he' - x/2 * hr'
      have hg := tangent x y
      change x^2+y^2+K*(x-y)^2-(x+Certificate.slope*y)^2 = K*(x-(3*r/2)*y)^2 at hg
      rw [hx'] at hg
      apply le_trans (grow_curve hst h₁ h₃.symm)
      apply le_trans _ (grow_line h₂ (h₃.trans he))
      have hs := ht.trans (hst.trans h₁)
      have hm := improvement.2.1
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hg]⟩
    rw [threshold,if_neg h']
    exact grow_curve hst hsu he

def check (d : Fin 9 → ℝ) (b : ℝ) : Prop :=
  let M := ∑ i, excess d b i
  let s := max (d 0-b) (M/2)
  let t := M-s
  d 7 ≤ b ∧ b ≤ d 2 ∧ 0 ≤ t ∧ t ≤ s ∧ threshold s t / 2 + (b-d 7) ≤ d 8

theorem canonical (d : Fin 9 → ℝ) : capped d ↔ ∃ b, check d b := by
  constructor
  · rintro ⟨b,u,v,hl,hh,hv,huv,hu,he,hf⟩
    let s := max (d 0-b) ((u+v)/2)
    have hvu : (u+v)/2 ≤ s := le_max_right _ _
    have hs : s ≤ u := max_le hu (by linarith)
    have hts : u+v-s ≤ s := by linarith
    refine ⟨b,?_⟩
    unfold check
    rw [he]
    refine ⟨hl,hh,by change 0 ≤ u+v-s; linarith,hts,?_⟩
    have hr := spread (v := v) (by linarith : 0 ≤ u+v-s) hts hs (by ring)
    linarith only [hf,hr]
  · rintro ⟨b,hl,hh,ht,hst,hf⟩
    let M := ∑ i, excess d b i
    let s := max (d 0-b) (M/2)
    exact ⟨b,s,M-s,hl,hh,ht,hst,le_max_left _ _,by change M = s+(M-s); ring,hf⟩

theorem no_middle {d : Fin 9 → ℝ} (hd : Antitone d) (h : d 2 = d 7) :
    capped d ↔ passes d := by
  refine ⟨?_,capped_of_passes hd⟩
  rintro ⟨b,s,t,hl,hu,_,_,hs,he,hf⟩
  obtain rfl : b = d 2 := le_antisymm hu (h.trans_le hl)
  have hz (i : Fin 9) (hi : 2 ≤ i) : excess d (d 2) i = 0 :=
    max_eq_right (sub_nonpos.mpr (hd hi))
  have he' : d 0-d 2+(d 1-d 2) = s+t := by
    rw [← he,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have hh (i : Fin 7) := hz i.succ.succ (by change 2 ≤ i.val + 1 + 1; omega)
    simp only [hh,Finset.sum_const_zero,add_zero]
    change _ = excess d (d 2) 0 + excess d (d 2) 1
    rw [excess,excess,max_eq_left (sub_nonneg.mpr (hd (by decide : (0 : Fin 9) ≤ 2))),
      max_eq_left (sub_nonneg.mpr (hd (by decide : (1 : Fin 9) ≤ 2)))]
  have hc := spread (sub_nonneg.mpr (hd (by decide : (1 : Fin 9) ≤ 2)))
    (sub_le_sub (hd (by decide : (0 : Fin 9) ≤ 1)) le_rfl) hs he'
  unfold passes
  linarith only [hc,hf]

theorem threshold_gap {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    s^2+t^2 < (threshold s t)^2 := by
  have hs := ht.trans hst
  unfold threshold
  split
  next h =>
    have h₀ : Real.sqrt 2 < 3/2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have h₁ : 2*t < s := by linarith only [h,mul_lt_mul_of_pos_right h₀ hs]
    have h₂ : 1/4 < Certificate.slope := by unfold Certificate.slope; linarith only [h₀]
    have h₃ : s + t/4 < s + Certificate.slope*t := by linarith only [mul_lt_mul_of_pos_right h₂ ht]
    have h₄ : (s+t/4)^2 < (s+Certificate.slope*t)^2 := by gcongr
    linarith only [h₄,mul_lt_mul_of_pos_right h₁ ht,sq_nonneg t]
  next =>
    have hk := constant.1
    rw [Real.sq_sqrt (by positivity)]
    exact lt_add_of_pos_right _ (mul_pos hk (sq_pos_of_pos (sub_pos.mpr hst)))

/-- No choice of the clipping level or weights proves the strictly
unequal, positive two-spike boundary by this test. -/
theorem boundary_gap {d : Fin 9 → ℝ} (hd : Antitone d) (hflat : d 2 = d 8)
    (ht : d 8 < d 1) (hs : d 1 < d 0)
    (he : (d 0-d 8)^2+(d 1-d 8)^2 = 4*(d 8)^2) : ¬ capped d := by
  have h7 : d 7 = d 8 := le_antisymm ((hd (by decide : (2 : Fin 9) ≤ 7)).trans_eq hflat)
    (hd (by decide))
  rw [no_middle hd (hflat.trans h7.symm),passes,hflat,h7]
  intro h
  have hst := sub_lt_sub_right hs (d 8)
  have hn := threshold_nonneg (sub_pos.mpr ht).le hst.le
  have hh := threshold_gap (sub_pos.mpr ht) hst
  linarith only [hh,he,pow_le_pow_left₀ hn
    (show threshold (d 0-d 8) (d 1-d 8) ≤ 2*d 8 by linarith only [h]) 2]

end E19.Ordered

/-!
## Worst ratio between the sufficient and necessary radii

The ratio is attained on the linear part at t = slope * s.
-/
namespace E19.Ordered
open Certificate
open scoped ComplexOrder MatrixOrder
variable {s t : ℝ}

theorem ratio_constant : K*(1-Real.sqrt 2/3)^2 < Certificate.slope^2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : Certificate.slope^2-K*(1-Real.sqrt 2/3)^2 = (37-26*Real.sqrt 2)/18 := by
    unfold K Certificate.slope
    linear_combination (115-8*Real.sqrt 2)/252 * h
  have hpos : 26*Real.sqrt 2 < 37 := by nlinarith only [h]
  linarith only [he,hpos]

theorem ratio_bound (ht : 0 ≤ t) (hst : t ≤ s) :
    (threshold s t)^2 ≤ (1+Certificate.slope^2)*(s^2+t^2) := by
  unfold threshold
  split
  · linarith only [sq_nonneg (t-Certificate.slope*s)]
  next h =>
    have hs := ht.trans hst
    have hk := constant.1
    have hh : s-t ≤ (1-Real.sqrt 2/3)*s := by linarith only [h]
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hst) hh 2) hk.le
    rw [Real.sq_sqrt (by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_right ratio_constant.le (sq_nonneg s),
      mul_nonneg (sq_nonneg Certificate.slope) (sq_nonneg t)]

theorem ratio_attained (hs : 0 ≤ s) :
    (threshold s (Certificate.slope*s))^2 =
      (1+Certificate.slope^2)*(s^2+(Certificate.slope*s)^2) := by
  have h₁ : 3*Certificate.slope ≤ Real.sqrt 2 := by
    nlinarith [improvement.2.2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2]
  rw [threshold,if_pos (show 3*(Certificate.slope*s) ≤ Real.sqrt 2*s by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ hs)]
  ring

theorem uniform_disk {x y : Sites → ℂ} (h : OrthoPair x y)
    (ht : 0 ≤ t) (hst : t ≤ s)
    (hr : (1+Certificate.slope^2)*(s^2+t^2) ≤ 4) :
    ASep (state x y s t) := by
  apply absolute_separable h ht hst
  exact le_of_sq_le_sq (by linarith only [ratio_bound ht hst,hr]) (by norm_num)

end E19.Ordered
