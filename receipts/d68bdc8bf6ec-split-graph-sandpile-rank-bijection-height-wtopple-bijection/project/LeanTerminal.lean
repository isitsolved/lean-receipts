import LeanWaves

namespace SplitSandpile

private theorem stationary_future {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ)
    (hi : afterRound o g i = afterRound o g (i+1)) (j : ℕ) :
    afterRound o g (i+j) = afterRound o g i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step o g (afterRound o g (i+j)) = _
    rw [ih]
    exact hi.symm

theorem terminal_fixed {n d : ℕ} (o : Order) (g : Gaps n d) :
    step o g (afterRound o g (n+d)) = afterRound o g (n+d) := by
  by_contra h
  have moving (i : ℕ) (hi : i ≤ n+d) : afterRound o g i ≠ afterRound o g (i+1) := by
    intro he
    have h1 := stationary_future o g i he (n+d-i)
    have h2 := stationary_future o g i he (n+d-i+1)
    rw [show i+(n+d-i)=n+d by omega] at h1
    rw [show i+(n+d-i+1)=n+d+1 by omega] at h2
    exact h (h2.trans h1.symm)
  have rank (i : ℕ) (hi : i ≤ n+d+1) :
      i ≤ (afterRound o g i).1 + (afterRound o g i).2 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h0 := ih (by omega)
      obtain ⟨h1,h2⟩ := after_mono_succ o g i
      have hm := moving i (by omega)
      have hc : (afterRound o g i).1 ≠ (afterRound o g (i+1)).1 ∨
          (afterRound o g i).2 ≠ (afterRound o g (i+1)).2 := by
        by_contra! he
        exact hm (Prod.ext he.1 he.2)
      omega
  obtain ⟨bu,bv⟩ := after_bound o g (n+d+1)
  have := rank (n+d+1) (by omega)
  change _ ≤ n at bu
  change _ ≤ d at bv
  omega

theorem same_fixed {n d : ℕ} (g : Gaps n d) (a : Counts) :
    step .cti g a = a ↔ step .itc g a = a := by
  rw [step_eq_iff,step_eq_iff]
  rfl

private theorem below_fixed_state {n d : ℕ} (o : Order) (g : Gaps n d) (a : Counts)
    (ha : step o g a = a) (i : ℕ) : afterRound o g i ≤ a := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ i ih => exact (step_mono o g ih).trans_eq ha

/-- The two schedules burn exactly the same terminal numbers of vertices,
including on configurations which are not recurrent. -/
theorem terminal_agreement {n d : ℕ} (g : Gaps n d) :
    afterRound .cti g (n+d) = afterRound .itc g (n+d) := by
  apply le_antisymm
  · exact below_fixed_state _ g _ ((same_fixed g _).mpr (terminal_fixed .itc g)) _
  · exact below_fixed_state _ g _ ((same_fixed g _).mp (terminal_fixed .cti g)) _

theorem finishes_iff {n d : ℕ} (g : Gaps n d) :
    finishes .cti g ↔ finishes .itc g := by
  simp only [finishes,terminal_agreement g]

abbrev Profile (N : ℕ) := Fin N → Fin (N+1)

def totalProfile {n d : ℕ} (o : Order) (g : Gaps n d) : Profile (n+d) := fun i ↦
  ⟨(wave o g i).1+(wave o g i).2, by
    obtain ⟨h1,h2⟩ := after_bound o g (i.val+1)
    change _ ≤ n at h1
    change _ ≤ d at h2
    dsimp [wave]
    omega⟩

def weightedDelay {N : ℕ} (s : Profile N) := ∑ i, i.val*(s i).val

theorem delay_profile {n d : ℕ} (o : Order) (g : Gaps n d) :
    delay o g = weightedDelay (totalProfile o g) := by
  simpa only [delay,weightedDelay,totalProfile] using
    (Fin.sum_univ_eq_sum_range (fun i ↦ i*((wave o g i).1+(wave o g i).2)) (n+d)).symm

def profileCount (o : Order) (n d ell : ℕ) (s : Profile (n+d)) : ℕ :=
  (Finset.univ.filter fun g : Gaps n d ↦ Sorted g ∧ finishes o g ∧ level g = ell ∧
    totalProfile o g = s).card

theorem joint_sum_profiles (o : Order) (n d ell r : ℕ) :
    joint o n d ell r =
      ∑ s ∈ Finset.univ.filter (fun s : Profile (n+d) ↦ weightedDelay s = r),
        profileCount o n d ell s := by
  classical
  let configs := Finset.univ.filter (fun g : Gaps n d ↦ Sorted g ∧ finishes o g ∧ level g = ell)
  let profiles := Finset.univ.filter (fun s : Profile (n+d) ↦ weightedDelay s = r)
  have h := Finset.sum_card_fiberwise_eq_card_filter configs profiles (totalProfile o)
  have hf (s : Profile (n+d)) :
      (configs.filter (fun g ↦ totalProfile o g = s)).card = profileCount o n d ell s := by
    congr 1
    ext g
    simp [configs, and_assoc]
  have he : (configs.filter (fun g ↦ totalProfile o g ∈ profiles)).card = joint o n d ell r := by
    congr 1
    ext g
    simp [configs,profiles,delay_profile,and_assoc]
  simpa only [hf,he,profiles] using h.symm

theorem joint_of_profiles {n d ell : ℕ} (h : ∀ s, profileCount .cti n d ell s =
    profileCount .itc n d ell s) (r : ℕ) : joint .cti n d ell r = joint .itc n d ell r := by
  simp only [joint_sum_profiles,h]

end SplitSandpile
