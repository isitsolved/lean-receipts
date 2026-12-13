import CapTransport101
import CapTick101

namespace CapOffset101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapTick101 CapTransport101 Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {P Q C : Ω → ℕ} {f : Ω → ℤ}

def diff (P Q : Ω → ℕ) (x : Ω) : ℤ := P x - (Q x : ℤ)
def E (μ : Measure Ω) (P : Ω → ℕ) : ℝ≥0∞ := ∫⁻ x, (P x : ℝ≥0∞) ∂μ
def maxCost (T : Ω → Ω) (f : Ω → ℤ) (n : ℕ) (x : Ω) := (peak T f n x).toNat
def due (T : Ω → Ω) (P Q : Ω → ℕ) (n : ℕ) (x : Ω) :=
  if 0 < peak T (diff P Q) n x then Q x else 0
def reached (T : Ω → Ω) (f : Ω → ℤ) (x : Ω) := ∃ n, 0 < walkSum T f n x
def covered (T : Ω → Ω) (P Q : Ω → ℕ) (x : Ω) :=
  if reached T (diff P Q) x then Q x else 0

theorem meas_diff (hP : Measurable P) (hQ : Measurable Q) : Measurable (diff P Q) :=
  (measurable_of_countable (fun u : ℕ × ℕ => (u.1:ℤ)-u.2)).comp (hP.prodMk hQ)

theorem meas_peak (ht : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (peak T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun u : ℤ × ℤ => max (0:ℤ) (u.1+u.2))).comp
      (hf.prodMk (ih.comp ht))

theorem meas_maxCost (ht : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (maxCost T f n) :=
  (measurable_of_countable Int.toNat).comp (meas_peak ht hf n)

theorem meas_walk (ht : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (walkSum T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun u : ℤ × ℤ => u.1+u.2)).comp
      (hf.prodMk (ih.comp ht))

theorem meas_due (ht : Measurable T) (hP : Measurable P) (hQ : Measurable Q) (n : ℕ) :
    Measurable (due T P Q n) :=
  Measurable.ite (measurableSet_lt measurable_const (meas_peak ht (meas_diff hP hQ) n))
    hQ measurable_const

omit [MeasurableSpace Ω] in
theorem charge (T : Ω → Ω) (P Q : Ω → ℕ) (n : ℕ) (x : Ω) :
    due T P Q n x + maxCost T (diff P Q) n x ≤ P x + maxCost T (diff P Q) n (T x) := by
  have h := finite_max T (diff P Q) n x
  have h₁ := peak_nonneg T (diff P Q) n x
  have h₂ := peak_nonneg T (diff P Q) n (T x)
  unfold due maxCost
  unfold selected at h
  split <;> rename_i hc
  · rw [if_pos hc] at h
    unfold diff at *
    omega
  rw [if_neg hc] at h
  omega

theorem E_mono {A B : Ω → ℕ} (h : ∀ x, A x ≤ B x) : E μ A ≤ E μ B :=
  lintegral_mono (fun x => Nat.cast_le.mpr (h x))

theorem toEN {A : Ω → ℕ} (h : Measurable A) : Measurable (fun x => (A x : ℝ≥0∞)) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp h

theorem E_add {A B : Ω → ℕ} (h : Measurable A) :
    E μ (fun x => A x + B x) = E μ A + E μ B := by
  unfold E
  simp only [Nat.cast_add]
  exact lintegral_add_left (toEN h) _

theorem E_scale (μ : Measure Ω) (q : ℕ) (C : Ω → ℕ) :
    E μ (fun x => q * C x) = q * E μ C := by
  unfold E
  simp only [Nat.cast_mul]
  exact lintegral_const_mul' _ _ (ENNReal.natCast_ne_top q)

theorem E_preserve (ht : MeasurePreserving T μ μ) {A : Ω → ℕ} (ha : Measurable A) :
    E μ (fun x => A (T x)) = E μ A :=
  ht.lintegral_comp (toEN ha)

theorem peak_cost (ht : MeasurePreserving T μ μ) (hP : Measurable P) (hQ : Measurable Q)
    (hp : E μ P < ⊤) (n : ℕ) : E μ (maxCost T (diff P Q) n) < ⊤ := by
  induction n with
  | zero => simp [E,maxCost,peak]
  | succ n ih =>
    have h : E μ (maxCost T (diff P Q) (n+1)) ≤
        E μ (fun x => P x+maxCost T (diff P Q) n (T x)) := by
      apply E_mono
      intro x
      unfold maxCost
      rw [peak]
      unfold diff
      omega
    rw [E_add hP,E_preserve ht (meas_maxCost ht.measurable (meas_diff hP hQ) n)] at h
    exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨hp,ih⟩)

theorem due_le (ht : MeasurePreserving T μ μ) (hP : Measurable P) (hQ : Measurable Q)
    (hp : E μ P < ⊤) (n : ℕ) : E μ (due T P Q n) ≤ E μ P := by
  have h := E_mono (μ:=μ) (charge T P Q n)
  rw [E_add (meas_due ht.measurable hP hQ n),E_add hP,
    E_preserve ht (meas_maxCost ht.measurable (meas_diff hP hQ) n)] at h
  exact (ENNReal.add_le_add_iff_right (peak_cost ht hP hQ hp n).ne).mp h

omit [MeasurableSpace Ω] in
theorem due_mono (T : Ω → Ω) (P Q : Ω → ℕ) : Monotone (due T P Q) := by
  intro m n h x
  unfold due
  by_cases hp : 0 < peak T (diff P Q) m x
  · rw [if_pos hp,if_pos (hp.trans_le (peak_mono _ _ h x))]
  rw [if_neg hp]
  exact Nat.zero_le _

omit [MeasurableSpace Ω] in
theorem covered_iSup (T : Ω → Ω) (P Q : Ω → ℕ) (x : Ω) :
    (covered T P Q x : ℝ≥0∞) = ⨆ n, (due T P Q n x : ℝ≥0∞) := by
  apply le_antisymm
  · unfold covered
    split
    · rename_i h
      obtain ⟨n,hn⟩ := h
      apply le_iSup_of_le n
      rw [due,if_pos ((peak_pos_iff _ _ _ _).mpr ⟨n,le_rfl,hn⟩)]
    simp
  apply iSup_le
  intro n
  unfold due
  split
  · rename_i hn
    obtain ⟨k,_,hk⟩ := (peak_pos_iff _ _ _ _).mp hn
    rw [covered,if_pos (show reached T (diff P Q) x from ⟨k,hk⟩)]
  simp

theorem maximal (ht : MeasurePreserving T μ μ) (hP : Measurable P) (hQ : Measurable Q)
    (hp : E μ P < ⊤) : E μ (covered T P Q) ≤ E μ P := by
  let F := fun n x => (due T P Q n x : ℝ≥0∞)
  have hf (n : ℕ) : Measurable (F n) := toEN (meas_due ht.measurable hP hQ n)
  have hi : Monotone F := fun _ _ h x => Nat.cast_le.mpr (due_mono T P Q h x)
  unfold E
  simp only [covered_iSup]
  rw [lintegral_iSup hf hi]
  exact iSup_le (due_le ht hP hQ hp)

def mask (A : Ω → Prop) (C : Ω → ℕ) (x : Ω) : ℕ := if A x then C x else 0
def mass (A : Ω → Prop) (x : Ω) : ℕ := if A x then 1 else 0
def slope (q : ℕ) (C : Ω → ℕ) (x : Ω) : ℤ := 1 - (↑(q * C x) : ℤ)
def weak (T : Ω → Ω) (q : ℕ) (C : Ω → ℕ) (x : Ω) :=
  ∀ K : ℤ, ∃ n : ℕ, K < walkSum T (slope q C) n x

variable {A : Ω → Prop} {q : ℕ}

theorem E_mass (μ : Measure Ω) (hA : Measurable A) : E μ (mass A)=μ {x | A x} := by
  rw [←lintegral_indicator_one hA.setOf]
  unfold E
  apply lintegral_congr
  intro x
  by_cases hx : A x <;> simp [mass,Set.indicator,hx]

theorem meas_mask (ha : Measurable A) (hc : Measurable C) : Measurable (mask A C) :=
  Measurable.ite ha.setOf hc measurable_const

theorem meas_mass (ha : Measurable A) : Measurable (mass A) :=
  Measurable.ite ha.setOf measurable_const measurable_const

theorem meas_scale (q : ℕ) (hc : Measurable C) : Measurable (fun x => q*C x) :=
  (measurable_of_countable (fun n => q*n)).comp hc

theorem meas_slope (q : ℕ) (hc : Measurable C) : Measurable (slope q C) :=
  (measurable_of_countable (fun n : ℕ => 1 - (↑(q*n) : ℤ))).comp hc

theorem meas_weak (ht : Measurable T) (q : ℕ) (hc : Measurable C) :
    Measurable (weak T q C) :=
  Measurable.forall (fun _ => Measurable.exists (fun n =>
    Measurable.lt measurable_const (meas_walk ht (meas_slope q hc) n)))

omit [MeasurableSpace Ω] in
theorem weak_fixed (T : Ω → Ω) (q : ℕ) (C : Ω → ℕ) (x : Ω) :
    weak T q C (T x) ↔ weak T q C x := by
  let f := slope q C
  constructor
  · intro h K
    obtain ⟨n,hn⟩ := h (K - f x)
    exact ⟨n+1,by change K<walkSum T f (n+1) x;rw [walkSum];change K-f x<walkSum T f n (T x) at hn; omega⟩
  intro h K
  obtain ⟨n,hn⟩ := h (max 0 (K + f x))
  change max 0 (K + f x) < walkSum T f n x at hn
  cases n with
  | zero => rw [walkSum] at hn;omega
  | succ n =>
    rw [walkSum] at hn
    exact ⟨n,by change K<walkSum T f n (T x);omega⟩

omit [MeasurableSpace Ω] in
theorem walk_gate (h : ∀ x, A (T x) ↔ A x) (q : ℕ) (C : Ω → ℕ)
    (n : ℕ) {x : Ω} (hx : A x) :
    walkSum T (diff (mass A) (fun y => q * mask A C y)) n x=walkSum T (slope q C) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walkSum,walkSum,ih ((h x).mpr hx)]
    simp [diff,mass,hx,mask,slope]

theorem low (ht : MeasurePreserving T μ μ) (htot : μ Set.univ < ⊤)
    (hA : Measurable A) (hc : Measurable C)
    (h : ∀ x, A (T x) ↔ A x) (hw : ∀ x, A x → weak T q C x) :
    q * E μ (mask A C) ≤ μ {x | A x} := by
  have hf : E μ (mass A) < ⊤ := by
    rw [E_mass μ hA]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) htot
  have hm := maximal ht (meas_mass hA) (meas_scale q (meas_mask hA hc)) hf
  rw [E_mass μ hA] at hm
  rw [←E_scale]
  refine (E_mono ?_).trans hm
  intro x
  by_cases hx : A x
  · obtain ⟨n,hn⟩ := hw x hx 0
    have hp : reached T (diff (mass A) (fun y => q * mask A C y)) x :=
      ⟨n,by rwa [walk_gate h q C n hx]⟩
    rw [covered,if_pos hp]
  simp [mask,hx]

def excess (q : ℕ) (C D : Ω → ℕ) (x : Ω) := 2*q*(C x-D x)

omit [MeasurableSpace Ω] in
theorem walk_excess (T : Ω → Ω) (q : ℕ) (C D : Ω → ℕ) (n : ℕ) (x : Ω) :
    walkSum T (slope (2*q) D) n x - 2*walkSum T (slope q C) n x ≤
      walkSum T (diff (excess q C D) (fun _ => 1)) n x := by
  induction n generalizing x with
  | zero => simp [walkSum]
  | succ n ih =>
    have hi := ih (T x)
    rw [walkSum,walkSum,walkSum]
    have hh : slope (2*q) D x - 2*slope q C x ≤ diff (excess q C D) (fun _ => 1) x := by
      simp only [slope,diff,excess,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      have ht : (C x : ℤ) - D x ≤ (↑(C x - D x) : ℤ) := by omega
      have hg := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℤ) ≤ 2*q)
      linarith
    omega

omit [MeasurableSpace Ω] in
theorem gain {D : Ω → ℕ} {x : Ω} (hw : ¬weak T q C x) (hd : weak T (2*q) D x) :
    reached T (diff (excess q C D) (fun _ => 1)) x := by
  unfold weak at hw
  push Not at hw
  obtain ⟨K,hK⟩ := hw
  obtain ⟨n,hn⟩ := hd (2*K)
  have h := hK n
  exact ⟨n,lt_of_lt_of_le (by omega) (walk_excess T q C D n x)⟩

theorem meas_excess {D : Ω → ℕ} (q : ℕ) (hc : Measurable C) (hd : Measurable D) :
    Measurable (excess q C D) :=
  (measurable_of_countable (fun u : ℕ × ℕ => 2*q*(u.1-u.2))).comp (hc.prodMk hd)

theorem high {D : Ω → ℕ} (ht : MeasurePreserving T μ μ) (hA : Measurable A)
    (hc : Measurable C) (hd : Measurable D) (hf : E μ (excess q C D) < ⊤)
    (hw : ∀ x, A x → ¬weak T q C x) (hw' : ∀ x, A x → weak T (2*q) D x) :
    μ {x | A x} ≤ E μ (excess q C D) := by
  rw [←E_mass μ hA]
  refine (E_mono ?_).trans (maximal ht (meas_excess q hc hd)
    (measurable_const (a:=(1:ℕ))) hf)
  intro x
  by_cases hx : A x
  · rw [covered,if_pos (gain (hw x hx) (hw' x hx)),mass,if_pos hx]
  simp [mass,hx]

theorem tail_zero (S : ℕ → Ω → ℕ) (hS : ∀ j, Measurable (S j))
    (ha : ∀ᵐ x ∂μ, Antitone (fun j => S j x)) (hf : E μ (S 0) < ⊤)
    (hz : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, S j x=0) :
    Tendsto (fun j => E μ (S j)) atTop (𝓝 0) := by
  let F := fun j x => (S j x : ℝ≥0∞)
  have h₁ : ∀ᵐ x ∂μ, Antitone (fun j => F j x) :=
    ha.mono fun _ hx _ _ h => Nat.cast_le.mpr (hx h)
  have h₂ : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 0) := by
    filter_upwards [hz] with x hx
    exact tendsto_const_nhds.congr' (hx.mono (fun _ he => by simp [F,he]))
  have h := lintegral_tendsto_of_tendsto_of_antitone (F:=fun _ => 0)
    (fun j => (toEN (hS j)).aemeasurable) h₁ hf.ne h₂
  simpa only [E,lintegral_const,zero_mul] using h

theorem persist (ht : MeasurePreserving T μ μ) (q : ℕ)
    (S : ℕ → Ω → ℕ) (D : Ω → ℕ) (hS : ∀ j, Measurable (S j)) (hD : Measurable D)
    (ha : ∀ᵐ x ∂μ, Antitone (fun j => S j x)) (hf : E μ (S 0) < ⊤)
    (hz : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, S j x=D x) :
    ∀ᵐ x ∂μ, (∀ j, ¬weak T q (S j) x) → ¬weak T (2*q) D x := by
  let R := fun j => excess q (S j) D
  have hr (j : ℕ) : Measurable (R j) := meas_excess _ (hS j) hD
  have hr' : ∀ᵐ x ∂μ, Antitone (fun j => R j x) :=
    ha.mono fun _ hx _ _ h => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hx h) _)
  have hr₀ : E μ (R 0) < ⊤ := by
    apply lt_of_le_of_lt (b:=E μ (fun x => (2*q)*S 0 x))
    · exact E_mono fun x => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [E_scale]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hf
  have hrz : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, R j x=0 :=
    hz.mono (fun _ hx => hx.mono (fun _ he => by simp [R,excess,he]))
  have hlim := tail_zero R hr hr' hr₀ hrz
  let A := fun x => (∀ j, ¬weak T q (S j) x) ∧ weak T (2*q) D x
  have hA : Measurable A := (Measurable.forall (fun j =>
    (meas_weak ht.measurable q (hS j)).not)).and (meas_weak ht.measurable (2*q) hD)
  have hn (j : ℕ) : μ {x | A x} ≤ E μ (R j) := by
    have hm : E μ (R j) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_ae (hr'.mono (fun _ hx => Nat.cast_le.mpr
        (hx (Nat.zero_le j))))) hr₀
    exact high ht hA (hS j) hD hm (fun _ hx => hx.1 j) (fun _ hx => hx.2)
  have hzero : μ {x | A x}=0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (Eventually.of_forall hn))
  rw [ae_iff]
  simpa only [Classical.not_imp,not_not,A] using hzero

def window (T : Ω → Ω) (C : Ω → ℕ) : ℕ → Ω → ℕ
  | 0,_ => 0
  | n+1,x => C x+window T C n (T x)

omit [MeasurableSpace Ω] in
theorem signed_window (T : Ω → Ω) (q : ℕ) (C : Ω → ℕ) (n : ℕ) (x : Ω) :
    walkSum T (slope q C) n x = n - (↑(q * window T C n x) : ℤ) := by
  induction n generalizing x with
  | zero => simp [walkSum,window]
  | succ n ih =>
    rw [walkSum,window,ih]
    simp only [slope,Nat.mul_add,Nat.cast_add,Nat.cast_one]
    omega

omit [MeasurableSpace Ω] in
theorem eventually_dense {x : Ω} (h : ¬weak T q C x) :
    ∀ᶠ n in atTop, n ≤ 2*q*window T C n x := by
  unfold weak at h
  push Not at h
  obtain ⟨K,hK⟩ := h
  filter_upwards [eventually_ge_atTop (2*K.toNat)] with n hn
  have hs := hK n
  rw [signed_window] at hs
  rw [Nat.mul_assoc]
  omega

theorem lower_rate (ht : MeasurePreserving T μ μ) (q : ℕ)
    (S : ℕ → Ω → ℕ) (D : Ω → ℕ) (hS : ∀ j, Measurable (S j)) (hD : Measurable D)
    (ha : ∀ᵐ x ∂μ, Antitone (fun j => S j x)) (hf : E μ (S 0) < ⊤)
    (hz : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, S j x=D x) :
    ∀ᵐ x ∂μ, (∀ j, ¬weak T q (S j) x) → ∀ᶠ n in atTop, n ≤ (2*(2*q))*window T D n x :=
  (persist ht q S D hS hD ha hf hz).mono (fun _ hx h => eventually_dense (hx h))

end
end CapOffset101

#print axioms CapOffset101.maximal
#print axioms CapOffset101.weak_fixed
#print axioms CapOffset101.low
#print axioms CapOffset101.gain
#print axioms CapOffset101.high
#print axioms CapOffset101.tail_zero
#print axioms CapOffset101.persist
#print axioms CapOffset101.eventually_dense
#print axioms CapOffset101.lower_rate
