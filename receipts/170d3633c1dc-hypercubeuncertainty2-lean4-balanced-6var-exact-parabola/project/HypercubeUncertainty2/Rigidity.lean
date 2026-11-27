import HypercubeUncertainty2.Walsh

/-!
# Near-Bent Rigidity and Forbidden Distance Window Around Bent Functions

Formalizes Section 2 of `iis:2611.00032`:
- `near_bent_rigidity` (Lemma 1): For `m ≥ 3`, every `f : Vec (2*m) → ZMod 2` with
  `∀ ω, |W f ω| ≤ 2^m + 2` satisfies `∃ g, IsBent g ∧ distH f g ≤ 1`.
- `bent_dist_ge`: Any two distinct bent functions in `2m` variables have Hamming
  distance at least `2^m` (3-line Walsh proof, avoiding Rothaus's theorem!).
- `forbidden_bent_window` (Corollary 1): For `m ≥ 3`, if `f₁` is bent and
  `2 ≤ distH f₁ f₂ ≤ 2^m - 2`, then `∃ ω, |W f₂ ω| ≥ 2^m + 4`.
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-- Lemma 1 (Exact Rigidity of Near-Bent Functions):
    If `m ≥ 3` and `|W f ω| ≤ 2^m + 2` everywhere, then `d_H(f, g) ≤ 1` for some bent `g`. -/
theorem near_bent_rigidity {m : ℕ} (hm : 3 ≤ m) (f : Vec (2 * m) → ZMod 2)
    (hW : ∀ ω : Vec (2 * m), |W f ω| ≤ (2 : ℤ) ^ m + 2) :
    ∃ g : Vec (2 * m) → ZMod 2, IsBent g ∧ distH f g ≤ 1 := by
  have h2m_ge2 : 2 ≤ 2 * m := by omega
  have h2m_ge3 : 3 ≤ 2 * m := by omega
  have h8_dvd_2m : (8 : ℤ) ∣ (2 : ℤ) ^ m := by
    have : (2 : ℤ) ^ m = 8 * (2 : ℤ) ^ (m - 3) := by
      calc (2 : ℤ) ^ m = (2 : ℤ) ^ (3 + (m - 3)) := by rw [Nat.add_sub_of_le hm]
        _ = 8 * (2 : ℤ) ^ (m - 3) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (m - 3), this⟩
  have h4_dvd_2m : (4 : ℤ) ∣ (2 : ℤ) ^ m := dvd_trans (by decide) h8_dvd_2m
  by_cases heven : Even (wt f)
  · -- Even weight: `4 ∣ W f ω` forces `|W f ω| ≤ 2^m`, so `f` is already bent!
    refine ⟨f, ?_, ?_⟩
    · have hle : ∀ ω : Vec (2 * m), |W f ω| ≤ (2 : ℤ) ^ m := by
        intro ω
        have hdvd := four_dvd_W_of_even_wt h2m_ge2 f heven ω
        have hbd := hW ω
        rcases hdvd with ⟨k, hk⟩
        rcases h4_dvd_2m with ⟨q, hq⟩
        rw [hk] at hbd ⊢
        rw [hq] at hbd ⊢
        have hqpos : 0 ≤ q := by
          have : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
          linarith
        have hkab : |4 * k| = 4 * |k| := by rw [abs_mul]; norm_num
        rw [hkab] at hbd ⊢
        omega
      have hsq_le : ∀ ω : Vec (2 * m), (W f ω) ^ 2 ≤ (2 : ℤ) ^ (2 * m) := by
        intro ω
        have h1 := hle ω
        have h2 : (W f ω) ^ 2 = |W f ω| ^ 2 := (sq_abs _).symm
        rw [h2]
        calc |W f ω| ^ 2 ≤ ((2 : ℤ) ^ m) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (2 : ℤ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
      have hsum_eq : ∑ ω : Vec (2 * m), ((2 : ℤ) ^ (2 * m) - (W f ω) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
          nsmul_eq_mul, parseval_W]
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_add]
        have : 2 * m + 2 * m = 2 * (2 * m) := by ring
        rw [this]; ring
      intro ω
      have hzero : (2 : ℤ) ^ (2 * m) - (W f ω) ^ 2 = 0 := by
        have hnonneg : ∀ a ∈ (Finset.univ : Finset (Vec (2 * m))),
            0 ≤ (2 : ℤ) ^ (2 * m) - (W f a) ^ 2 := fun a _ => sub_nonneg.mpr (hsq_le a)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq ω (Finset.mem_univ ω)
      have hsq : |W f ω| ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
        rw [sq_abs, ← pow_mul, mul_comm m 2]; linarith
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
      nlinarith [abs_nonneg (W f ω)]
    · simp [distH]
  · -- Odd weight: `W f ω ≡ 2 [ZMOD 4]` everywhere, so `l(ω) = ((W f ω - 2)/4) mod 2` is affine!
    have hodd : ∃ k : ℕ, wt f = 2 * k + 1 := Nat.not_even_iff_odd.mp heven
    have hWmod4 : ∀ ω : Vec (2 * m), (4 : ℤ) ∣ (W f ω - 2) := by
      intro ω
      rcases hodd with ⟨k, hk⟩
      have h := W_mod_four h2m_ge2 f ω
      have h2 : (4 : ℤ) ∣ (2 * (wt f : ℤ) - 2) := ⟨k, by omega⟩
      have := dvd_add h h2
      simpa [sub_add_sub_cancel] using this
    let l : Vec (2 * m) → ZMod 2 := fun ω => (((W f ω - 2) / 4 : ℤ) : ZMod 2)
    have hl_diff : ∀ a u v : Vec (2 * m), l a + l (a + u) + l (a + v) + l (a + u + v) = 0 := by
      intro a u v
      have h8 := W_second_diff_mod_eight h2m_ge3 f a u v
      have ha := Int.mul_ediv_cancel' (hWmod4 a)
      have hau := Int.mul_ediv_cancel' (hWmod4 (a + u))
      have hav := Int.mul_ediv_cancel' (hWmod4 (a + v))
      have hauv := Int.mul_ediv_cancel' (hWmod4 (a + u + v))
      have hdiv2 : (2 : ℤ) ∣
          ((W f a - 2) / 4 + (W f (a + u) - 2) / 4 +
            (W f (a + v) - 2) / 4 + (W f (a + u + v) - 2) / 4) := by
        rcases h8 with ⟨t, ht⟩
        refine ⟨t - 1, ?_⟩
        linarith
      simp only [l, ← Int.cast_add]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hdiv2
    rcases affine_of_second_diff_zero l hl_diff with ⟨u, c, hl_eq⟩
    -- Define `f̃(x) = f(x + u) + c`
    let ft : Vec (2 * m) → ZMod 2 := fun x => f (x + u) + c
    have hWft : ∀ ω : Vec (2 * m), W ft ω = sgn (dotProduct ω u + c) * W f ω := by
      intro ω
      simp only [ft]
      rw [W_add_const, W_translate, sgn_add]
      ring
    have hWft_bd : ∀ ω : Vec (2 * m), |W ft ω| ≤ (2 : ℤ) ^ m + 2 := by
      intro ω
      rw [hWft, abs_mul, abs_sgn, one_mul]
      exact hW ω
    have hWft_mod8 : ∀ ω : Vec (2 * m), (8 : ℤ) ∣ (W ft ω - 2) := by
      intro ω
      rw [hWft]
      have h4 := Int.mul_ediv_cancel' (hWmod4 ω)
      set q := (W f ω - 2) / 4 with hq_def
      have hWf : W f ω = 4 * q + 2 := by linarith
      have hlq : (q : ZMod 2) = dotProduct ω u + c := hl_eq ω
      rw [hWf]
      rcases zmod2_cases (dotProduct ω u + c) with huc | huc
      · rw [huc, sgn_zero, one_mul]
        rw [huc] at hlq
        have hdvd2 : (2 : ℤ) ∣ q := by
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hlq
        rcases hdvd2 with ⟨t, ht⟩
        exact ⟨t, by linarith⟩
      · rw [huc, sgn_one]
        rw [huc] at hlq
        have hdvd2 : (2 : ℤ) ∣ (q + 1) := by
          have : ((q + 1 : ℤ) : ZMod 2) = 0 := by
            push_cast; rw [hlq]; decide
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (q + 1) 2).mp this
        rcases hdvd2 with ⟨t, ht⟩
        exact ⟨-t, by linarith⟩
    -- Now `T(ω) = W ft ω - 2 ∈ [-2^m, 2^m]` everywhere!
    let T : Vec (2 * m) → ℤ := fun ω => W ft ω - 2
    have hT_bd : ∀ ω : Vec (2 * m), |T ω| ≤ (2 : ℤ) ^ m := by
      intro ω
      have hbd := hWft_bd ω
      have h8 := hWft_mod8 ω
      rcases h8 with ⟨k, hk⟩
      rcases h8_dvd_2m with ⟨q, hq⟩
      have hqpos : 0 ≤ q := by
        have : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
        linarith
      have hT : T ω = 8 * k := hk
      have hWf : W ft ω = 8 * k + 2 := by linarith
      rw [hT, hq]
      rw [hWf, hq] at hbd
      rw [abs_le] at hbd ⊢
      omega
    have hT_sq_le : ∀ ω : Vec (2 * m), (T ω) ^ 2 ≤ (2 : ℤ) ^ (2 * m) := by
      intro ω
      have h1 := hT_bd ω
      rw [← sq_abs]
      calc |T ω| ^ 2 ≤ ((2 : ℤ) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (2 : ℤ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    -- Show `ft 0 = 0` by contradiction from `∑ T^2`!
    have hft0 : ft 0 = 0 := by
      by_contra hne
      have hft1 : ft 0 = 1 := by
        rcases zmod2_cases (ft 0) with h0 | h0
        · exact absurd h0 hne
        · exact h0
      have hsumT : ∑ ω : Vec (2 * m), (T ω) ^ 2 = (2 : ℤ) ^ (4 * m) + 8 * (2 : ℤ) ^ (2 * m) := by
        have hexp : ∀ ω : Vec (2 * m), (T ω) ^ 2 = (W ft ω) ^ 2 - 4 * W ft ω + 4 := fun ω => by
          simp only [T]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          parseval_W, sum_W, hft1, sgn_one, Finset.sum_const, Finset.card_univ, card_vec,
          nsmul_eq_mul]
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        have h4m : (2 : ℤ) ^ (2 * (2 * m)) = (2 : ℤ) ^ (4 * m) := by congr 1; ring
        rw [h4m]; ring
      have hsumT_le : ∑ ω : Vec (2 * m), (T ω) ^ 2 ≤ (2 : ℤ) ^ (4 * m) := by
        calc ∑ ω : Vec (2 * m), (T ω) ^ 2
            ≤ ∑ _ω : Vec (2 * m), (2 : ℤ) ^ (2 * m) := Finset.sum_le_sum fun ω _ => hT_sq_le ω
          _ = (2 : ℤ) ^ (2 * m) * (2 : ℤ) ^ (2 * m) := by
              rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]
              simp only [Nat.cast_pow, Nat.cast_ofNat]
          _ = (2 : ℤ) ^ (4 * m) := by rw [← pow_add]; congr 1; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * m) := by positivity
      linarith
    -- Flip single point `u` in `f`: `g(x) = f(x) + δ_u(x)`!
    let g : Vec (2 * m) → ZMod 2 := fun x => f x + if x = u then 1 else 0
    let gt : Vec (2 * m) → ZMod 2 := fun x => ft x + if x = 0 then 1 else 0
    have hgt_eq : ∀ x : Vec (2 * m), gt x = g (x + u) + c := by
      intro x
      simp only [gt, ft, g]
      have hiff : (x = 0) ↔ (x + u = u) := by
        constructor
        · intro h; simp [h]
        · intro h
          calc x = (x + u) + u := by rw [add_assoc, vec_add_self, add_zero]
            _ = u + u := by rw [h]
            _ = 0 := vec_add_self u
      simp_rw [hiff]
      ring
    have hWgt : ∀ ω : Vec (2 * m), W gt ω = T ω := by
      intro ω
      simp only [gt, T]
      rw [W_flip_point, hft0, sgn_zero, dotProduct_zero, sgn_zero]
      ring
    have hgt_bent : IsBent gt := by
      have hsum_eq : ∑ ω : Vec (2 * m), ((2 : ℤ) ^ (2 * m) - (W gt ω) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
          nsmul_eq_mul, parseval_W]
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_add]
        have : 2 * m + 2 * m = 2 * (2 * m) := by ring
        rw [this]; ring
      intro ω
      have hzero : (2 : ℤ) ^ (2 * m) - (W gt ω) ^ 2 = 0 := by
        have hnonneg : ∀ a ∈ (Finset.univ : Finset (Vec (2 * m))),
            0 ≤ (2 : ℤ) ^ (2 * m) - (W gt a) ^ 2 := fun a _ => by
          rw [hWgt]; exact sub_nonneg.mpr (hT_sq_le a)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq ω (Finset.mem_univ ω)
      have hsq : |W gt ω| ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
        rw [sq_abs, ← pow_mul, mul_comm m 2]; linarith
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
      nlinarith [abs_nonneg (W gt ω)]
    have hg_bent : IsBent g := by
      intro ω
      have hrel : W gt ω = sgn (dotProduct ω u + c) * W g ω := by
        have hfn : gt = fun x => g (x + u) + c := funext hgt_eq
        rw [hfn, W_add_const, W_translate, sgn_add]; ring
      have h1 := hgt_bent ω
      rw [hrel, abs_mul, abs_sgn, one_mul] at h1
      exact h1
    refine ⟨g, hg_bent, ?_⟩
    have hfilt : Finset.univ.filter (fun x : Vec (2 * m) => f x ≠ g x) = {u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
    simp [distH, hfilt]

/-- Three-line Walsh proof that any two distinct bent functions in `2m` variables have
    Hamming distance at least `2^m` (no Rothaus theorem or ANF needed!). -/
theorem bent_dist_ge {m : ℕ} {f₁ f₂ : Vec (2 * m) → ZMod 2}
    (hb₁ : IsBent f₁) (hb₂ : IsBent f₂) (hne : f₁ ≠ f₂) :
    2 ^ m ≤ distH f₁ f₂ := by
  -- Since `f₁ ≠ f₂`, Walsh inversion guarantees some `ω₀` with `W f₁ ω₀ ≠ W f₂ ω₀`.
  have hex : ∃ ω : Vec (2 * m), W f₁ ω ≠ W f₂ ω := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    have h1 := walsh_walsh (fun y => sgn (f₁ y)) x
    have h2 := walsh_walsh (fun y => sgn (f₂ y)) x
    have hweq : walsh (fun y => sgn (f₁ y)) = walsh (fun y => sgn (f₂ y)) := funext hall
    rw [hweq] at h1
    have hsgn : sgn (f₁ x) = sgn (f₂ x) := by
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * m) := by positivity
      nlinarith
    rcases zmod2_cases (f₁ x) with hfx | hfx<;> rcases zmod2_cases (f₂ x) with hgx | hgx<;> simp_all [sgn]
  rcases hex with ⟨ω, hω⟩
  have h1 := hb₁ ω
  have h2 := hb₂ ω
  have hdiff_abs : |W f₁ ω - W f₂ ω| = 2 * (2 : ℤ) ^ m := by
    rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m) |>.mp h1 with h1p | h1n <;>
    rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m) |>.mp h2 with h2p | h2n
    · exact absurd (by linarith) hω
    · rw [h1p, h2n, sub_neg_eq_add, abs_of_nonneg (by positivity)]; ring
    · rw [h1n, h2p]; rw [abs_of_nonpos (by linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ m by positivity])]; ring
    · exact absurd (by linarith) hω
  have hdiff_le : |W f₁ ω - W f₂ ω| ≤ 2 * (distH f₁ f₂ : ℤ) := by
    have hsub : W f₁ ω - W f₂ ω =
        ∑ x ∈ Finset.univ.filter (fun x => f₁ x ≠ f₂ x),
          (sgn (f₁ x) - sgn (f₂ x)) * sgn (dotProduct ω x) := by
      simp only [W, walsh, ← Finset.sum_sub_distrib]
      have hterm : ∀ x : Vec (2 * m),
          sgn (f₁ x) * sgn (dotProduct ω x) - sgn (f₂ x) * sgn (dotProduct ω x) =
          if f₁ x ≠ f₂ x then (sgn (f₁ x) - sgn (f₂ x)) * sgn (dotProduct ω x) else 0 := by
        intro x
        by_cases h : f₁ x ≠ f₂ x
        · rw [if_pos h]; ring
        · push Not at h; rw [if_neg (not_not.mpr h), h]; ring
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsub]
    calc |∑ x ∈ Finset.univ.filter (fun x => f₁ x ≠ f₂ x),
            (sgn (f₁ x) - sgn (f₂ x)) * sgn (dotProduct ω x)|
        ≤ ∑ x ∈ Finset.univ.filter (fun x => f₁ x ≠ f₂ x),
            |(sgn (f₁ x) - sgn (f₂ x)) * sgn (dotProduct ω x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.univ.filter (fun x => f₁ x ≠ f₂ x), (2 : ℤ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_sgn, mul_one]
          rcases zmod2_cases (f₁ x) with hfx | hfx <;> rcases zmod2_cases (f₂ x) with hgx | hgx <;>
            rw [hfx, hgx] <;> decide
      _ = 2 * (distH f₁ f₂ : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, distH]; ring
  have hcast : ((2 : ℤ) ^ m) ≤ (distH f₁ f₂ : ℤ) := by linarith
  exact_mod_cast hcast

/-- Triangle inequality for Hamming distance. -/
lemma distH_triangle {m : ℕ} (f g h : Vec m → ZMod 2) :
    distH f h ≤ distH f g + distH g h := by
  simp only [distH]
  calc (Finset.univ.filter (fun x => f x ≠ h x)).card
      ≤ ((Finset.univ.filter (fun x => f x ≠ g x)) ∪
          (Finset.univ.filter (fun x => g x ≠ h x))).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
        by_cases hfg : f x = g x
        · right; rwa [← hfg]
        · left; exact hfg
    _ ≤ _ := Finset.card_union_le _ _

/-- Corollary 1 (Forbidden Distance Window Around Bent Functions):
    If `m ≥ 3`, `f₁` is bent, and `2 ≤ distH f₁ f₂ ≤ 2^m - 2`, then `f₂` cannot satisfy
    `|W f₂ ω| ≤ 2^m + 2` everywhere. -/
theorem forbidden_bent_window {m : ℕ} (hm : 3 ≤ m)
    {f₁ f₂ : Vec (2 * m) → ZMod 2} (hb₁ : IsBent f₁)
    (hd_lo : 2 ≤ distH f₁ f₂) (hd_hi : distH f₁ f₂ ≤ 2 ^ m - 2) :
    ¬ (∀ ω : Vec (2 * m), |W f₂ ω| ≤ (2 : ℤ) ^ m + 2) := by
  intro hW
  rcases near_bent_rigidity hm f₂ hW with ⟨g, hgbent, hdg⟩
  have hne : f₁ ≠ g := by
    intro heq
    subst heq
    have hsym : distH f₁ f₂ = distH f₂ f₁ := by
      simp only [distH]; congr 1; ext x; simp [ne_comm]
    omega
  have hge := bent_dist_ge hb₁ hgbent hne
  have htri := distH_triangle f₁ f₂ g
  have hpow : 2 ≤ 2 ^ m := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  omega

end HypercubeUncertainty2
