import G3Weighted104

/-! The supremum over all independent thresholds and all centers is taken
after the law has been fixed. No measurable choice is used. -/

namespace Erdos104.Sampling
open Finset Erdos104Valuation OrderDet UnitCircleNetwork.Chords CapVal101 CapScaleVal101 WithZero
open scoped Classical
noncomputable section

variable {K X V D P F : Type} [Field K] [DecidableEq V] [Field F]
    [Fintype X] [Fintype D] [DecidableEq D] {A : Subring K}

def lengths (μ : Law X) (δ : ℝ) (v : LocalOrder K) (f g : X → K) : Set ℝ :=
  {t | t = 0 ∨ (0 < t ∧ ∃ a b α β, gap μ v (fun i => f i - a) (fun i => g i - b) α β t δ)}

def width (μ : Law X) (δ : ℝ) (v : LocalOrder K) (f g : X → K) :=
  sSup (lengths μ δ v f g)

theorem inside_add {v : LocalOrder K} {x y : K} {s : ℝ}
    (hx : v.inside s x) (hy : v.inside s y) : v.inside s (x+y) := by
  rcases eq_or_ne x 0 with e|e
  · simpa [e] using hy
  rcases eq_or_ne y 0 with f|f
  · simpa [f] using hx
  rcases eq_or_ne (x+y) 0 with h|h
  · exact Or.inl h
  have hh : min (v.ord x:ℝ) (v.ord y:ℝ) ≤ (v.ord (x+y):ℝ) := by
    exact_mod_cast v.add e f h
  exact Or.inr ((lt_min (hx.resolve_left e) (hy.resolve_left f)).trans_le hh)

theorem inside_sub {v : LocalOrder K} {x y : K} {s : ℝ}
    (hx : v.inside s x) (hy : v.inside s y) : v.inside s (x-y) := by
  rw [sub_eq_add_neg]
  exact inside_add hx ((inside_neg _ _ _).mpr hy)

theorem small_or_full (μ : Law X) {M : ℝ} (cap : ∀ i, μ.wt i ≤ M)
    {v : LocalOrder K} {f : X → K} (inj : Function.Injective f)
    (unit : ∀ i j, i ≠ j → v.ord (f i-f j) = 0) (a : K) (s : ℝ) :
    μ.mass (disk v (fun i => f i-a) s) ≤ M ∨ ∀ i, v.inside s (f i-a) := by
  let A := disk v (fun i => f i-a) s
  by_cases h : ∃ i j, i ≠ j ∧ A i ∧ A j
  · right
    obtain ⟨i,j,ne,hx,hy⟩ := h
    have hh : v.inside s (f i-f j) := by
      simpa only [sub_sub_sub_cancel_right] using
        inside_sub (show v.inside s (f i-a) from hx) (show v.inside s (f j-a) from hy)
    have hs := hh.resolve_left (sub_ne_zero.mpr (fun eq => ne (inj eq)))
    rw [unit i j ne,Int.cast_zero] at hs
    intro k
    by_cases hki : k=i
    · exact hki.symm ▸ hx
    have near : v.inside s (f k-f i) := Or.inr (by rw [unit k i hki,Int.cast_zero]; exact hs)
    simpa only [sub_add_sub_cancel] using inside_add near (show v.inside s (f i-a) from hx)
  · left
    obtain ⟨i,hi⟩|hh := em (∃ i, A i)
    · apply le_trans _ ((μ.singleton i).le.trans (cap i))
      apply μ.mono
      intro j hj
      exact by_contra fun ne => h ⟨j,i,ne,hj,hi⟩
    · push Not at hh
      change μ.mass A ≤ M
      simpa only [Law.mass,if_neg (hh _),sum_const_zero] using μ.cap_nn cap

theorem no_gap (μ : Law X) {M δ : ℝ} (cap : ∀ i, μ.wt i ≤ M) (large : M < δ)
    {v : LocalOrder K} {f : X → K} (inj : Function.Injective f)
    (unit : ∀ i j, i ≠ j → v.ord (f i-f j) = 0) (a : K) (g : X → K)
    {α β t : ℝ} (ht : 0 ≤ t) : ¬gap μ v (fun i => f i-a) g α β t δ := by
  let A := disk v (fun i => f i-a) (α+t)
  let U := disk v (fun i => f i-a) α
  let B := disk v g (β+t)
  let V := disk v g β
  have sub : ∀ i, B i → V i := by
    intro i h
    exact Or.imp_right (lt_of_le_of_lt (le_add_of_nonneg_right ht)) h
  have pos := (μ.cap_nn cap).trans_lt large
  intro h
  change μ.mass U*μ.mass V+δ ≤ μ.mass (fun i => A i ∧ B i) ∨
    μ.mass (fun i => U i ∧ V i)+δ ≤ μ.mass A*μ.mass B at h
  rcases small_or_full μ cap inj unit a (α+t) with sm|all
  · change μ.mass A ≤ M at sm
    rcases h with h|h
    · have le : μ.mass (fun i => A i ∧ B i) ≤ μ.mass A := μ.mono fun _ hi => hi.1
      linarith only [le,h,sm,large,mul_nonneg (μ.mass_nonneg U) (μ.mass_nonneg V)]
    · have le := mul_le_of_le_one_right (μ.mass_nonneg A) (μ.mass_le_one B)
      linarith only [le,h,sm,large,μ.mass_nonneg (fun i => U i ∧ V i)]
  · have hU : ∀ i, U i :=
      fun i => Or.imp_right (lt_of_le_of_lt (le_add_of_nonneg_right ht)) (all i)
    rcases h with h|h
    · have e : μ.mass U = 1 :=
        le_antisymm (μ.mass_le_one _) (μ.full.ge.trans (μ.mono fun i _ => hU i))
      have le : μ.mass (fun i => A i ∧ B i) ≤ μ.mass V := μ.mono fun i hi => sub i hi.2
      rw [e,one_mul] at h
      linarith only [le,h,pos]
    · have le : μ.mass B ≤ μ.mass (fun i => U i ∧ V i) :=
        μ.mono fun i hi => ⟨hU i,sub i hi⟩
      linarith only [le,h,pos,mul_le_of_le_one_left (μ.mass_nonneg B) (μ.mass_le_one A)]

theorem width_zero (μ : Law X) {M δ : ℝ} (cap : ∀ i, μ.wt i ≤ M) (large : M < δ)
    {v : LocalOrder K} {f : X → K} (inj : Function.Injective f)
    (unit : ∀ i j, i ≠ j → v.ord (f i-f j) = 0) (g : X → K) :
    width μ δ v f g = 0 := by
  have e : lengths μ δ v f g = {0} := by
    ext t
    constructor
    · rintro (ht|⟨ht,a,b,α,β,h⟩)
      · exact ht
      · exact (no_gap μ cap large inj unit a _ ht.le h).elim
    · exact Or.inl
  rw [width,e,csSup_singleton]

/-- Finite independent suprema: a different width and two centers are
permitted at each place. No choice of the law may vary with the place. -/
theorem sum_of_sup (S : Finset P) (Q : P → Set ℝ) (zero : ∀ p, 0 ∈ Q p)
    {C : ℝ} (hc : 0 < C) {B : ℝ}
    (bound : ∀ t : P → ℝ, (∀ p ∈ S, t p ∈ Q p) → C*(∑ p ∈ S, t p) ≤ B) :
    C*(∑ p ∈ S, sSup (Q p)) ≤ B := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact bound _ (fun _ h => (notMem_empty _ h).elim)
  | @insert p S hp ih =>
    rw [sum_insert hp,mul_add,← le_sub_iff_add_le,mul_comm,← le_div_iff₀ hc]
    apply csSup_le ⟨0,zero p⟩
    intro x hx
    rw [le_div_iff₀ hc]
    have h : C*(∑ q ∈ S, sSup (Q q)) ≤ B-C*x := by
      apply ih
      intro t ht
      let r := fun q => if q=p then x else t q
      have hr : ∀ q ∈ insert p S, r q ∈ Q q := by
        intro q hq
        rcases mem_insert.mp hq with h|h
        · subst q; simpa [r] using hx
        · have ne : q ≠ p := fun e => hp (e ▸ h)
          simpa [r,ne] using ht q h
      have eq : (∑ q ∈ insert p S, r q) = x+∑ q ∈ S, t q := by
        rw [sum_insert hp]
        congr 1
        · exact if_pos rfl
        · exact sum_congr rfl fun q hq => if_neg (show q ≠ p from fun e => hp (e ▸ hq))
      have b := bound _ hr
      rw [eq] at b
      linarith only [b]
    linarith only [h]

theorem pick_lengths (μ : Law X) {δ : ℝ} (S : Finset P) (v : P → LocalOrder K)
    (f g : X → K) (t : P → ℝ)
    (h : ∀ p ∈ S, t p ∈ lengths μ δ (v p) f g) :
    (∀ p ∈ S, 0 ≤ t p) ∧ ∃ a b : P → K, ∀ p ∈ S, 0 < t p → ∃ α β,
      gap μ (v p) (fun i => f i-a p) (fun i => g i-b p) α β (t p) δ := by
  constructor
  · intro p hp
    rcases h p hp with h|⟨h,_⟩
    · exact h.ge
    · exact h.le
  have E : ∀ p, ∃ a b : K, p ∈ S → 0 < t p → ∃ α β,
      gap μ (v p) (fun i => f i-a) (fun i => g i-b) α β (t p) δ := by
    intro p
    by_cases q : p ∈ S ∧ 0 < t p
    · obtain ⟨_,a,b,hg⟩ := (h p q.1).resolve_left q.2.ne'
      exact ⟨a,b,fun _ _ => hg⟩
    · exact ⟨0,0,fun hp ht => (q ⟨hp,ht⟩).elim⟩
  choose a b H using E
  exact ⟨a,b,H⟩

theorem cap_lt {M δ : ℝ} (hM : 0 ≤ M) {n d : ℕ}
    (sparse : ((d:ℝ)^2 + 2*d)^2*M + (d:ℝ)^2*n*M ≤ 1/4)
    (large : 32 ≤ δ*d) : M < δ := by
  have hd : 1 ≤ d := by
    by_contra! h
    have eq : d = 0 := by omega
    norm_num [eq] at large
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : (d:ℝ) ≤ ((d:ℝ)^2+2*d)^2 := by
    have h : (d:ℝ) ≤ (d:ℝ)^2+2*d := by linarith only [hd',sq_nonneg (d:ℝ)]
    exact h.trans (le_self_pow₀ (hd'.trans h) (by decide))
  by_contra! h
  have nn : (0:ℝ) ≤ (d:ℝ)^2*n*M := by positivity
  linarith only [sparse,large,nn,mul_le_mul_of_nonneg_right he hM,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d)]

theorem support_bounds (S : Finset P) (Q : P → Set ℝ) (zero : ∀ p, 0 ∈ Q p)
    {C : ℝ} (hc : 0 < C) {B : ℝ}
    (bound : ∀ t : P → ℝ, (∀ p ∈ S, t p ∈ Q p) → C*(∑ p ∈ S, t p) ≤ B)
    (p : P) (hp : p ∈ S) : BddAbove (Q p) := by
  refine ⟨B/C,?_⟩
  intro x hx
  let t := fun q => if q=p then x else 0
  have h : ∀ q ∈ S, t q ∈ Q q := by
    intro q _
    by_cases e : q=p
    · subst q; simpa [t] using hx
    · simpa [t,e] using zero q
  rw [le_div_iff₀ hc,mul_comm]
  simpa [t,hp] using bound t h

/-- Full width-supremum form of (14), retaining the same scale c as the
Gram application, zero outside commonSupport. The law and atom cap are
global, whereas thresholds and centers are selected separately per place. -/
theorem principal_width (μ : Law X) {M : ℝ} (small : ∀ i, μ.wt i ≤ M)
    (ev : A →+* F) (z : X → Pt A) (sep : separated (evalPts ev z))
    {n : ℕ} (thin : ∀ G, UnitCircleNetwork.T4.Plane (degree D) G → (∃ p, G p ≠ 0) →
      UnitCircleNetwork.AtMost (fun i => G (evalPts ev z i)=0) n)
    (sparse : ((Fintype.card D:ℝ)^2 + 2*Fintype.card D)^2*M + (Fintype.card D:ℝ)^2*n*M ≤ 1/4)
    {c δ : ℝ} (hc : 0 < c) (pos : 0 < δ)
    (size : 1200 ≤ δ^2*Fintype.card D) (large : 32 ≤ δ*Fintype.card D)
    (W : P → Valuation K ℤᵐ⁰) (pr : Principal W)
    (L U : Finset V) (f g : V → K) (e : X → V) (inj : Function.Injective e)
    (mem : ∀ i, e i ∈ L) (role : ∀ i, e i ∈ U)
    (agree : liftPts A z = fun i => (f (e i),g (e i)))
    (m : P → ℤ) :
    let S := commonSupport W pr L f g
    let hi := radius W L f g m
    let lo := fun p => -hi p
    let C := axisA S lo hi m (toFamily W) f
    let E := axisB S lo hi m (toFamily W) g
    ∀ (cut : ↥(cells S lo hi) → Bool) (I : ↥(cells S lo hi) → V → ℝ),
      Flags C E I →

      (∀ p, BddAbove (lengths μ δ (orders W p) (f ∘ e) (g ∘ e))) ∧
      (∀ p ∉ S, width μ δ (orders W p) (f ∘ e) (g ∘ e) = 0) ∧
      c*δ^2*(∑ p ∈ S, width μ δ (orders W p) (f ∘ e) (g ∘ e))/256 ≤
        (∑ l, kept cut c l)/(Fintype.card D:ℝ) +
        2*M^2*(∑ ij ∈ (U ×ˢ U).filter (fun ij => ij.1 ≠ ij.2),
            omission (skipped cut c) C E I ij) := by
  intro S hi lo C E cut I h
  let d := (Fintype.card D:ℝ)
  let scale := c*δ^2*d^3/256
  let Q := fun p => lengths μ δ (orders W p) (f ∘ e) (g ∘ e)
  let J := ∑ ij ∈ (U ×ˢ U).filter (fun ij => ij.1 ≠ ij.2), omission (skipped cut c) C E I ij
  let H := ∑ l, kept cut c l
  let B := d^2*H + 2*d^3*M^2*J
  have hd : 0 < d := by
    change 32 ≤ δ*d at large
    by_contra! h0
    linarith only [large,mul_nonpos_of_nonneg_of_nonpos pos.le h0]
  have hs : 0 < scale := by unfold scale; positivity
  have zero : ∀ p, 0 ∈ Q p := fun _ => Or.inl rfl
  have hb : ∀ t : P → ℝ, (∀ p ∈ S, t p ∈ Q p) → scale*(∑ p ∈ S, t p) ≤ B := by
    intro t ht
    obtain ⟨ht',a,b,hg⟩ := pick_lengths μ S (orders W) (f ∘ e) (g ∘ e) t ht
    have hw := principal_weighted μ small ev z sep thin sparse hc.le pos size large
      W pr L U f g e inj mem role agree m a b t cut I h ht' hg
    unfold scale
    rw [div_mul_eq_mul_div]
    exact hw
  have hsep := sep.lift
  rw [agree] at hsep
  have hu := off_support W pr L f g e mem hsep
  have big := cap_lt (μ.cap_nn small) sparse large
  have hu' : ∀ p ∉ S, ∀ i j, i ≠ j → (orders W p).ord ((f ∘ e) i-(f ∘ e) j) = 0 :=
    fun p hp i j ne => (hu p hp i j ne).1
  constructor
  · intro p
    by_cases hp : p ∈ S
    · exact support_bounds S Q zero hs hb p hp
    · refine ⟨0,?_⟩
      intro t hq
      rcases hq with eq|⟨ht,a,b,α,β,hg⟩
      · exact eq.le
      · exact (no_gap μ small big hsep.1 (hu' p hp) a _ ht.le hg).elim
  refine ⟨fun p hp => width_zero μ small big hsep.1 (hu' p hp) _,?_⟩
  have hall := sum_of_sup S Q zero hs hb
  change c*δ^2*(∑ p ∈ S, sSup (Q p))/256 ≤ H/d + 2*M^2*J
  apply le_of_mul_le_mul_left _ (pow_pos hd 3)
  calc
    _ = scale*(∑ p ∈ S, sSup (Q p)) := by unfold scale; ring
    _ ≤ B := hall
    _ = _ := by unfold B; field_simp

theorem inside_mono {v : LocalOrder K} {x : K} {s t : ℝ} (h : s ≤ t)
    (u : v.inside t x) : v.inside s x := Or.imp_right (lt_of_le_of_lt h) u

theorem two_slacks (μ : Law X) {δ : ℝ} (v : LocalOrder K) (f g : X → K)
    (a b : K) {α β α' β' t : ℝ} (ht : 0 < t)
    (hα : α+t ≤ α') (hβ : β+t ≤ β') :
    let x := fun i => f i - a
    let y := fun i => g i - b
    (μ.mass (disk v x α)*μ.mass (disk v y β) + δ ≤
       μ.mass (fun i => disk v x α' i ∧ disk v y β' i) ∨
     μ.mass (fun i => disk v x α i ∧ disk v y β i) + δ ≤
       μ.mass (disk v x α')*μ.mass (disk v y β')) →
    t ∈ lengths μ δ v f g := by
  intro x y h
  refine Or.inr ⟨ht,a,b,α,β,?_⟩
  rcases h with h|h
  · exact Or.inl (h.trans (μ.mono fun _ hi =>
      ⟨inside_mono hα hi.1,inside_mono hβ hi.2⟩))
  · exact Or.inr (h.trans (mul_le_mul
      (μ.mono fun _ hi => inside_mono hα hi)
      (μ.mono fun _ hi => inside_mono hβ hi)
      (μ.mass_nonneg _) (μ.mass_nonneg _)))

theorem width_sum (μ : Law X) (δ : ℝ) (v : P → LocalOrder K) (f g : X → K)
    (S : Finset P) (off : ∀ p ∉ S, width μ δ (v p) f g = 0) :
    ∑' p, width μ δ (v p) f g = ∑ p ∈ S, width μ δ (v p) f g :=
  tsum_eq_sum off

/-- For s strictly inside the unit cell, both opposite cutoffs are
constant. Left and right boundaries cannot both be included. -/
theorem inside_cell (v : LocalOrder K) (x y : K) (m j : ℤ) {s : ℝ}
    (jl : (j:ℝ) < s) (ju : s < (j:ℝ)+1) :
    (v.inside (m+s) x ↔ v.inside ((m+j:ℤ):ℝ) x) ∧
    (v.inside (-m-s) y ↔ v.inside ((-m-j-1:ℤ):ℝ) y) := by
  constructor
  · apply or_congr_right
    constructor
    · intro h
      push_cast
      linarith only [h,jl]
    · intro h
      have h' : m+j < v.ord x := by exact_mod_cast h
      have hh : (m:ℝ)+j+1 ≤ v.ord x := by
        exact_mod_cast (show m+j+1 ≤ v.ord x by omega)
      linarith only [hh,ju]
  · apply or_congr_right
    constructor
    · intro h
      push_cast
      linarith only [h,ju]
    · intro h
      have h' : -m-j-1 < v.ord y := by exact_mod_cast h
      have hh : -(m:ℝ)-j ≤ v.ord y := by
        exact_mod_cast (show -m-j ≤ v.ord y by omega)
      linarith only [hh,jl]

omit [DecidableEq V] in
theorem cell_labels (W : P → Valuation K ℤᵐ⁰) (S : Finset P)
    (lo hi m : P → ℤ) (f g : V → K) (t : ↥(cells S lo hi)) (i j : V)
    {s : ℝ} (hl : (t.val.2:ℝ) < s) (hu : s < (t.val.2:ℝ)+1) :
    let p := t.val.1
    ((orders W p).inside (m p+s) (f i-f j) ↔
      axisA S lo hi m (toFamily W) f t i = axisA S lo hi m (toFamily W) f t j) ∧
    ((orders W p).inside (-(m p:ℝ)-s) (g i-g j) ↔
      axisB S lo hi m (toFamily W) g t i = axisB S lo hi m (toFamily W) g t j) := by
  intro p
  have eq (a : ℤ) (z : K) : (orders W p).inside a z ↔
      (a : WithTop ℤ) < (toFamily W).value p z := by
    by_cases hz : z=0
    · simp [hz,LocalOrder.inside,(toFamily W).zero_top]
    · rw [family_at_nonzero W p hz,WithTop.coe_lt_coe]
      simp only [LocalOrder.inside, hz, false_or]
      exact_mod_cast Iff.rfl
  have ll := inside_cell (orders W p) (f i-f j) (g i-g j) (m p) t.val.2 hl hu
  constructor
  · rw [ll.1,eq]
    unfold axisA placeName
    rw [valName_eq]
  · rw [ll.2,eq]
    unfold axisB placeName
    rw [valName_eq]

end
end Erdos104.Sampling
