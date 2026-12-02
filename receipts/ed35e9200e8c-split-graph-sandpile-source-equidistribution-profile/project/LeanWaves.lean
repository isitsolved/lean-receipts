import Model

namespace SplitSandpile

theorem below_le {m h : ℕ} (x : Fin m → Fin h) (cap : ℕ) :
    below x cap ≤ m := by
  simpa [below] using
    (Finset.card_le_card (Finset.filter_subset (fun i => (x i).val < cap) Finset.univ))

theorem below_mono {m h : ℕ} (x : Fin m → Fin h) : Monotone (below x) := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  simpa using lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab

theorem caps_mono {n d : ℕ} (o : Order) (g : Gaps n d) : Monotone (caps o g) := by
  intro a b hab
  obtain ⟨ha,hb⟩ := hab
  cases o with
  | cti =>
    exact ⟨by dsimp [caps]; omega, Nat.succ_le_succ (below_mono g.1 (by omega))⟩
  | itc =>
    exact ⟨Nat.add_le_add_right
      (Nat.add_le_add ha (below_mono g.2 (Nat.add_le_add_right ha 1))) 1,
      Nat.succ_le_succ ha⟩

theorem step_mono {n d : ℕ} (o : Order) (g : Gaps n d) : Monotone (step o g) := by
  intro a b h
  exact ⟨below_mono _ (caps_mono o g h).1, below_mono _ (caps_mono o g h).2⟩

theorem after_mono_succ {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) :
    afterRound o g i ≤ afterRound o g (i+1) := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ i ih => exact step_mono o g ih

theorem after_bound {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) :
    afterRound o g i ≤ (n,d) := by
  cases i with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ i => exact ⟨below_le _ _,below_le _ _⟩

/-- The strict cutoffs already tested after i rounds, including a zero sentinel. -/
def capAt {n d : ℕ} (o : Order) (g : Gaps n d) : ℕ → Counts
  | 0 => (0,0)
  | i+1 => caps o g (afterRound o g i)

theorem after_eq_below {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) :
    afterRound o g i = (below g.1 (capAt o g i).1,below g.2 (capAt o g i).2) := by
  cases i with
  | zero => simp [afterRound, capAt, below]
  | succ i => rfl

theorem sorted_rank {m h : ℕ} {x : Fin m → Fin h} (hx : Monotone x)
    (j : Fin m) (cap : ℕ) : j.val < below x cap ↔ (x j).val < cap := by
  constructor
  · intro hj
    by_contra! hbad
    have hs : (Finset.univ.filter fun i => (x i).val < cap) ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra! hij
      have hxij : (x j).val ≤ (x i).val := hx hij
      exact (not_lt_of_ge (hbad.trans hxij)) (Finset.mem_filter.mp hi).2
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    exact (Nat.not_lt_of_ge this) hj
  · intro hj
    have hs : Finset.Iic j ⊆ (Finset.univ.filter fun i => (x i).val < cap) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hx (Finset.mem_Iic.mp hi)) hj⟩
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    exact this

theorem clique_batch_iff {n d : ℕ} {g : Gaps n d} (hg : Sorted g)
    (o : Order) (i : ℕ) (j : Fin n) :
    (afterRound o g i).1 ≤ j.val ∧ j.val < (afterRound o g (i+1)).1 ↔
    (capAt o g i).1 ≤ (g.1 j).val ∧ (g.1 j).val < (capAt o g (i+1)).1 := by
  rw [after_eq_below o g i, after_eq_below o g (i+1)]
  simp only [not_lt.symm, sorted_rank hg.1]

theorem indep_batch_iff {n d : ℕ} {g : Gaps n d} (hg : Sorted g)
    (o : Order) (i : ℕ) (j : Fin d) :
    (afterRound o g i).2 ≤ j.val ∧ j.val < (afterRound o g (i+1)).2 ↔
    (capAt o g i).2 ≤ (g.2 j).val ∧ (g.2 j).val < (capAt o g (i+1)).2 := by
  rw [after_eq_below o g i, after_eq_below o g (i+1)]
  simp only [not_lt.symm, sorted_rank hg.2]

/-- Capacities written using the prescribed cumulative counts, without consulting gaps. -/
def profileCaps (o : Order) (a b : Counts) : Counts :=
  match o with
  | .cti => (a.1+a.2+1,b.1+1)
  | .itc => (a.1+b.2+1,a.1+1)

theorem step_eq_iff {n d : ℕ} (o : Order) (g : Gaps n d) (a b : Counts) :
    step o g a = b ↔
      below g.1 (profileCaps o a b).1 = b.1 ∧ below g.2 (profileCaps o a b).2 = b.2 := by
  obtain ⟨p,q⟩ := b
  cases o <;> simp only [step,caps,profileCaps,Prod.mk.injEq] <;>
    constructor <;> rintro ⟨hp,hq⟩
  · exact ⟨hp,hp ▸ hq⟩
  · exact ⟨hp,hp.symm ▸ hq⟩
  · exact ⟨hq ▸ hp,hq⟩
  · exact ⟨hq.symm ▸ hp,hq⟩

theorem profile_iff {n d : ℕ} (o : Order) (g : Gaps n d)
    (a : ℕ → Counts) (k : ℕ) :
    (∀ i ≤ k, afterRound o g i = a i) ↔
    a 0 = (0,0) ∧ ∀ i < k,
      below g.1 (profileCaps o (a i) (a (i+1))).1 = (a (i+1)).1 ∧
      below g.2 (profileCaps o (a i) (a (i+1))).2 = (a (i+1)).2 := by
  constructor
  · intro h
    refine ⟨(h 0 (Nat.zero_le _)).symm,?_⟩
    intro i hi
    apply (step_eq_iff ..).mp
    rw [← h i (by omega), ← h (i+1) hi]
    rfl
  · rintro ⟨h0,hstep⟩ i
    induction i with
    | zero => intro _; exact h0.symm
    | succ i ih =>
      intro hi
      rw [afterRound,ih (by omega)]
      exact (step_eq_iff ..).mpr (hstep i hi)

def widthAt {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) : Counts :=
  ((capAt o g (i+1)).1 - (capAt o g i).1, (capAt o g (i+1)).2 - (capAt o g i).2)

theorem width_first_cti {n d : ℕ} (g : Gaps n d) :
    widthAt .cti g 0 = (1,(wave .cti g 0).1+1) := by
  simp [widthAt,capAt,caps,wave,afterRound,step]

theorem width_first_itc {n d : ℕ} (g : Gaps n d) :
    widthAt .itc g 0 = ((wave .itc g 0).2+1,1) := by
  simp [widthAt,capAt,caps,wave,afterRound,step]

theorem cap_succ_profile {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) :
    capAt o g (i+1) = profileCaps o (afterRound o g i) (afterRound o g (i+1)) := by
  cases o <;> rfl

theorem width_later_cti {n d : ℕ} (g : Gaps n d) (i : ℕ) :
    widthAt .cti g (i+1) =
      ((wave .cti g i).1+(wave .cti g i).2,(wave .cti g (i+1)).1) := by
  have h := after_mono_succ .cti g i
  obtain ⟨h1,h2⟩ := h
  simp only [widthAt,cap_succ_profile,profileCaps,wave,Prod.mk.injEq]
  constructor <;> omega

theorem width_later_itc {n d : ℕ} (g : Gaps n d) (i : ℕ) :
    widthAt .itc g (i+1) =
      ((wave .itc g i).1+(wave .itc g (i+1)).2,(wave .itc g i).1) := by
  obtain ⟨h1,_⟩ := after_mono_succ .itc g i
  obtain ⟨_,h2⟩ := after_mono_succ .itc g (i+1)
  simp only [widthAt,cap_succ_profile,profileCaps,wave,Prod.mk.injEq]
  constructor <;> omega

def indexPrefix {m : ℕ} (a : ℕ) : Finset (Fin m) := Finset.univ.filter (fun j => j.val < a)

def slice {m : ℕ} (a b : ℕ) : Finset (Fin m) := indexPrefix b \ indexPrefix a

@[simp] theorem mem_prefix {m : ℕ} {j : Fin m} {a : ℕ} : j ∈ indexPrefix a ↔ j.val < a := by
  simp [indexPrefix]

@[simp] theorem mem_slice {m : ℕ} {j : Fin m} {a b : ℕ} :
    j ∈ slice a b ↔ a ≤ j.val ∧ j.val < b := by
  simp [slice,and_comm]

theorem prefix_mono {m a b : ℕ} (h : a ≤ b) : @indexPrefix m a ⊆ indexPrefix b := by
  intro j hj
  exact mem_prefix.mpr (lt_of_lt_of_le (mem_prefix.mp hj) h)

theorem card_prefix {m a : ℕ} (ha : a ≤ m) : (@indexPrefix m a).card = a := by
  exact Fin.card_filter_val_lt.trans (Nat.min_eq_right ha)

theorem card_slice {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    (@slice m a b).card = b-a := by
  rw [slice,Finset.card_sdiff_of_subset (prefix_mono hab),card_prefix hb,card_prefix (hab.trans hb)]

def prefixSum {m h : ℕ} (x : Fin m → Fin h) (a : ℕ) : ℕ :=
  ∑ j ∈ indexPrefix a,(x j).val

def sliceLoss {m h : ℕ} (x : Fin m → Fin h) (a b cap : ℕ) : ℕ :=
  ∑ j ∈ slice a b, ((cap-1) - (x j).val)

theorem prefix_loss {m h : ℕ} (x : Fin m → Fin h) {a b cap : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) (hcap : ∀ j ∈ slice a b, (x j).val < cap) :
    prefixSum x b + sliceLoss x a b cap =
      prefixSum x a + (b-a)*(cap-1) := by
  have hsum : ∑ j ∈ slice a b, ((x j).val+(cap-1-(x j).val)) = (b-a)*(cap-1) := by
    calc
      _ = ∑ _j ∈ @slice m a b, (cap-1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := hcap j hj
        omega
      _ = _ := by simp [card_slice hab hb]
  have hsplit := Finset.sum_sdiff (s₂ := @indexPrefix m b) (f := fun j => (x j).val) (prefix_mono hab)
  rw [Finset.sum_add_distrib] at hsum
  change (∑ j ∈ indexPrefix b, (x j).val) + (∑ j ∈ slice a b, ((cap-1)-(x j).val)) =
    (∑ j ∈ indexPrefix a, (x j).val) + (b-a)*(cap-1)
  change (∑ j ∈ slice a b, (x j).val) + _ = _ at hsplit
  omega

def budget (p b : ℕ) : ℕ := p.choose 2 + p*b

theorem choose_add_two (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ', ih, Nat.choose_succ_succ']
    simp [Nat.mul_succ]
    omega

theorem budget_wave (p q a b : ℕ) :
    budget (p+a) (q+b) = budget p q + a.choose 2 + (a*(p+q)+b*(p+a)) := by
  unfold budget
  rw [choose_add_two]
  ring

def spent {n d : ℕ} (g : Gaps n d) (s : Counts) : ℕ :=
  prefixSum g.1 s.1 + prefixSum g.2 s.2

def loss {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) : ℕ :=
  let a := afterRound o g i
  let b := afterRound o g (i+1)
  let c := capAt o g (i+1)
  sliceLoss g.1 a.1 b.1 c.1 + sliceLoss g.2 a.2 b.2 c.2

theorem local_spent_identity {n d : ℕ} {g : Gaps n d} (hg : Sorted g) (o : Order) (i : ℕ) :
    spent g (afterRound o g (i+1)) + loss o g i =
      spent g (afterRound o g i) +
      ((wave o g i).1*((afterRound o g i).1+(afterRound o g i).2)
       +(wave o g i).2*((afterRound o g i).1+(wave o g i).1)) := by
  let a := afterRound o g i
  let b := afterRound o g (i+1)
  let c := capAt o g (i+1)
  have ha : a ≤ b := after_mono_succ o g i
  have hb : b ≤ (n,d) := after_bound o g (i+1)
  have hx : ∀ j ∈ slice a.1 b.1, (g.1 j).val < c.1 := by
    intro j hj
    exact ((clique_batch_iff hg o i j).mp (mem_slice.mp hj)).2
  have hy : ∀ j ∈ slice a.2 b.2, (g.2 j).val < c.2 := by
    intro j hj
    exact ((indep_batch_iff hg o i j).mp (mem_slice.mp hj)).2
  have h1 := prefix_loss g.1 ha.1 hb.1 hx
  have h2 := prefix_loss g.2 ha.2 hb.2 hy
  change (prefixSum g.1 b.1 + prefixSum g.2 b.2) +
    (sliceLoss g.1 a.1 b.1 c.1 + sliceLoss g.2 a.2 b.2 c.2) =
    (prefixSum g.1 a.1 + prefixSum g.2 a.2) +
    ((b.1-a.1)*(a.1+a.2)+(b.2-a.2)*(a.1+(b.1-a.1)))
  have hp : a.1+(b.1-a.1)=b.1 := Nat.add_sub_of_le ha.1
  have hq : a.2+(b.2-a.2)=b.2 := Nat.add_sub_of_le ha.2
  have hcaps : c = profileCaps o a b := cap_succ_profile o g i
  have hweight : (b.1-a.1)*(c.1-1)+(b.2-a.2)*(c.2-1) =
    (b.1-a.1)*(a.1+a.2)+(b.2-a.2)*(a.1+(b.1-a.1)) := by
    rw [hcaps]
    cases o with
    | cti => simp [profileCaps,hp]
    | itc =>
      simp only [profileCaps, Nat.add_sub_cancel]
      calc
        _ = (b.1-a.1)*(a.1+(a.2+(b.2-a.2))) + (b.2-a.2)*a.1 := by rw [hq]
        _ = _ := by ring
  omega

theorem accumulated_level {n d : ℕ} {g : Gaps n d} (hg : Sorted g) (o : Order) (i : ℕ) :
    spent g (afterRound o g i) +
       (∑ j ∈ Finset.range i, ((wave o g j).1.choose 2 + loss o g j)) =
    budget (afterRound o g i).1 (afterRound o g i).2 := by
  induction i with
  | zero => simp [afterRound,spent,prefixSum,indexPrefix,budget]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    let a := afterRound o g i
    let b := afterRound o g (i+1)
    let w := wave o g i
    have ha : a ≤ b := after_mono_succ o g i
    have hc : a.1+w.1=b.1 := Nat.add_sub_of_le ha.1
    have hd : a.2+w.2=b.2 := Nat.add_sub_of_le ha.2
    have hB := budget_wave a.1 a.2 w.1 w.2
    rw [hc,hd] at hB
    have hW := local_spent_identity hg o i
    change spent g b + loss o g i = spent g a + _ at hW
    change spent g a + _ = budget a.1 a.2 at ih
    change spent g b + (_ + (w.1.choose 2 + loss o g i)) = budget b.1 b.2
    change spent g b + loss o g i = spent g a + (w.1*(a.1+a.2)+w.2*(a.1+w.1)) at hW
    rw [hc] at hW
    omega

theorem level_decomposition {n d : ℕ} {g : Gaps n d} (hg : Sorted g) (o : Order)
    (hf : finishes o g) :
    level g = ∑ j ∈ Finset.range (n+d), ((wave o g j).1.choose 2 + loss o g j) := by
  have h := accumulated_level hg o (n+d)
  rw [show afterRound o g (n+d) = (n,d) from hf] at h
  have hall (m : ℕ) : @indexPrefix m m = Finset.univ := by
    ext j
    simp [j.isLt]
  simp only [spent,prefixSum,hall,budget] at h
  unfold level
  omega

end SplitSandpile
