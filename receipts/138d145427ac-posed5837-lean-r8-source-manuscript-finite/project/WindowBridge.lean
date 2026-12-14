import SmallWindow
import FourierTraceEnergy

/-! §§5,6,14. Supply (9) from logarithmic energy, and recover (10)
directly from (8) and (9). -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FinalWindow
  Trinomial.FourierTrace Trinomial.Residues
namespace Trinomial.WindowBridge
variable {p N k L E H n : ℕ} {σ : ℤ} {A : ℤ[X]}

lemma scale_bound : Real.sqrt (Real.exp 6 * 7) ≤ 180 := by
  have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he := pow_le_pow_left₀ (Real.exp_pos _).le h 12
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  apply (Real.sqrt_le_left (by norm_num)).mpr
  linarith

lemma log_identity (hk : k = L*H) :
    log (↑(p^k) : ℝ) = L*log ((p:ℝ)^H) := by
  rw [hk,mul_comm L H,pow_mul,Nat.cast_pow,Nat.cast_pow,log_pow]

lemma offset_bound (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hk : k = L*H) : |offset A| ≤ L*log ((p:ℝ)^H) := by
  have hp : p.Prime := hr.1
  have hp' := pow_pos hp.pos k
  have h1 : (A.eval 1).natAbs ∣ p^k := by
    obtain ⟨B,hB⟩ := ha.dvd
    have he : ((triZ p σ N k).eval 1).natAbs = p^k := by
      simp [triZ,sign_abs hr.2.1,Int.natAbs_mul,Int.natAbs_pow]
    rw [hB,eval_mul,Int.natAbs_mul] at he
    exact ⟨_,he.symm⟩
  have bounds (d : ℕ) (hd : d ∣ p^k) : 0 ≤ log d ∧ log d ≤ log (↑(p^k) : ℝ) := by
    have h : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hp'
    exact ⟨log_nonneg h,log_le_log (by linarith) (by exact_mod_cast Nat.le_of_dvd hp' hd)⟩
  obtain ⟨h2,h3⟩ := bounds _ h1
  obtain ⟨h4,h5⟩ := bounds _ (const_divides ha hr.2.1 hr.2.2.1)
  rw [← log_identity hk,offset]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma unit_offset (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*H) (hu : (A.eval 1).natAbs = 1) :
    offset A = -(A.natDegree/(E:ℝ))*log ((p:ℝ)^H) := by
  have hn : 0 < N := hr.2.2.1
  have hl : 0 < L := Nat.pos_of_ne_zero (by intro h;rw [hN,h,zero_mul] at hn;omega)
  have he : 0 < E := Nat.pos_of_ne_zero (by intro h;rw [hN,h,mul_zero] at hn;omega)
  have ht := norm_product ha hr.2.1
  rw [hu,mul_one] at ht
  have hc := congrArg (fun z : ℕ => log (z:ℝ)) ht
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,log_identity hk,hN,Nat.cast_mul] at hc
  rw [offset,hu,Nat.cast_one,Real.log_one,zero_sub]
  field_simp
  apply mul_left_cancel₀ (show (L:ℝ) ≠ 0 by positivity)
  linarith

lemma nine (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hM : 10000 ≤ log (2*(N:ℝ))) (hn : 1 ≤ n) :
    |rawG A n + offset A| ≤ log (2*N)*Real.sqrt (A.natDegree * log (2*N))*
      Real.sqrt n*log (2*n) := by
  have hlog := log_nonneg (show (1:ℝ) ≤ 2*n by exact_mod_cast (show 1 ≤ 2*n from by omega))
  refine (estimate9 hr ha hn).trans ?_
  unfold scale
  rw [← mul_assoc 48]
  have h : 48 * Real.sqrt (Real.exp 6 * 7) ≤ log (2*N) := by linarith [scale_bound]
  gcongr

lemma trace_bound (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A) (hn : 1 ≤ n) :
    |(inverseTrace (cpoly A).roots n).re| ≤ 180 *
      Real.sqrt (A.natDegree * log (2*N))*Real.sqrt n := by
  have h := T_energy ha (fun _ hj => energy_trace hr ha hj) n
  rw [real_trace _ hn,scale] at h
  exact h.trans (by gcongr;exact scale_bound)

section Estimates
variable {M L E l n X W G b S D t : ℝ}

lemma scaled_G (hM : 10000 ≤ M) (hL : M^200 ≤ L) (hl : 1/2 ≤ l)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hX : 0 ≤ X)
    (hb : |b| ≤ L*l) (hg : |G+b| ≤ M*X*log (2*n)) : |G/(L*l)| ≤ X+1 := by
  have hm : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hx : M*X*log (2*n) ≤ X*(L*l) := by
    calc
      _ ≤ M*X*(2*n) := by gcongr; exact Real.log_le_self (by positivity)
      _ ≤ M*X*(M*M^2) := by gcongr;linarith
      _ = X*M^4 := by ring
      _ ≤ X*M^4*(M*l) := le_mul_of_one_le_right (by positivity) (by nlinarith)
      _ = X*(M^5*l) := by ring
      _ ≤ _ := by
        have h5 := (pow_le_pow_right₀ hm (by decide : 5 ≤ 200)).trans hL
        gcongr
  rw [abs_div,abs_of_pos (by positivity : 0 < L*l),div_le_iff₀ (by positivity)]
  obtain ⟨ha,ha'⟩ := abs_le.mp (hg.trans hx)
  obtain ⟨hb,hb'⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma derive_ten (hM : 10000 ≤ M) (hL : M^200 ≤ L) (hE : M^10 ≤ E)
    (hl : 1/2 ≤ l) (hl' : l ≤ 3*M) (hW : L*E ≤ W)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hX : 0 ≤ X)
    (hg : |G| ≤ X+1) (ht : |S-D| ≤ 180*X)
    (h8 : |n*(2*S-D)-(W/(L*l)*(D-t)+n*t-2*n*G)|^4*L ≤ M^4) :
    |D-t| ≤ M*n*l*(X+M^6)/E := by
  have hm : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hcoef : E/(2*l) ≤ W/(L*l) - n := by
    have hnE : 2*l*n ≤ E := by
      calc
        _ ≤ M^2*M^2 := by gcongr;nlinarith
        _ = M^4 := by ring
        _ ≤ _ := (pow_le_pow_right₀ hm (by decide : 4 ≤ 10)).trans hE
    have hx : E/l ≤ W/(L*l) := by field_simp;linarith
    have hy : n ≤ E/(2*l) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show E/l = 2*(E/(2*l)) by field_simp]
  have herr := (error8 (by linarith) hL h8).trans
    (div_le_self (by norm_num) (one_le_pow₀ hm))
  have hbd : |(W/(L*l)-n)*(D-t)| ≤ n*(362*X+3) := by
    obtain ⟨h1,h2⟩ := abs_le.mp herr
    obtain ⟨h3,h4⟩ := abs_le.mp hg
    obtain ⟨h5,h6⟩ := abs_le.mp ht
    have he1 := mul_le_mul_of_nonneg_left h3 hn0.le
    have he2 := mul_le_mul_of_nonneg_left h4 hn0.le
    have he3 := mul_le_mul_of_nonneg_left h5 hn0.le
    have he4 := mul_le_mul_of_nonneg_left h6 hn0.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by positivity) hcoef)] at hbd
  have hfinal := (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans hbd
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hfinal
  apply (le_div_iff₀ hE0).mpr
  have h6 := one_le_pow₀ hm (n:=6)
  calc
    _ = E*|D-t| := by ring
    _ ≤ n*(362*X+3)*(2*l) := hfinal
    _ ≤ 10000*n*l*(X+1) := by
      have hpos : 0 ≤ n*l := by positivity
      have hpos' : 0 ≤ n*l*X := by positivity
      linarith
    _ ≤ _ := by gcongr

end Estimates

def Eq8 (A : ℤ[X]) (N L : ℕ) (l M : ℝ) (n : ℕ) : Prop :=
  let W := (N:ℝ)+1
  let t := A.natDegree/W
  |(n:ℝ)*(2*rawS A n-rawD A n) -
     (W/(L*l)*(rawD A n-t)+n*t-2*n*(rawG A n/(L*l)))|^4 * L ≤ M^4

theorem ten (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*H) :
    let M := log (2*(N:ℝ))
    let l := log ((p:ℝ)^H)
    let s := (A.natDegree:ℝ)
    10000 ≤ M → M^10 ≤ E → M^200 ≤ L → l ≤ 3*M →
    1 ≤ n → (n:ℝ) ≤ M^2 → Eq8 A N L l M n →
    |rawD A n - s/((N:ℝ)+1)| ≤ M*n*l*(Real.sqrt (s*M)*Real.sqrt n+M^6)/E := by
  intro M l s hm he hL hl' hn hn' h8
  have hp : p.Prime := hr.1
  have hk0 : 0 < k := hr.2.2.2.1
  have hH : 0 < H := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk;omega)
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hl : 1/2 ≤ l := by
    unfold l
    rw [log_pow]
    nlinarith [log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)]
  have hW : (L:ℝ)*E ≤ (N:ℝ)+1 := by rw [hN,Nat.cast_mul];linarith
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hX : 0 ≤ sqrt (s*M)*sqrt n := by positivity
  have h9 := nine hr ha hm hn
  rw [mul_assoc _ (sqrt _) (sqrt _)] at h9
  have hg := scaled_G hm hL hl hn0 hn' hX (offset_bound hr ha hk) h9
  refine derive_ten hm hL he hl hl' hW hn0 hn' hX hg ?_ h8
  rw [rawD,sub_sub_cancel,← mul_assoc]
  exact trace_bound hr ha hn

set_option maxHeartbeats 1500000 in
/-- The two applications of (8) are on potentially different sides.
The first needs the unit-at-one factor only in the small-ratio regime.
The second allows any proper side meeting the degree and ct bounds.
Both (9) and (10) have been discharged internally. -/
theorem two_windows {B : ℤ[X]} (hr : (p,σ,N,k) ∈ remaining)
    (ha : Side p σ N k A) (hu : (A.eval 1).natAbs = 1)
    (hb : Side p σ N k B) (hN : N = L*E) (hk : k = L*H) (hs : E ≤ B.natDegree) :
    let M := log (2*(N:ℝ))
    let l := log ((p:ℝ)^H)
    10000 ≤ M → M^10 ≤ E → M^200 ≤ L → l ≤ 3*M →
    A.natDegree ≤ (E:ℝ)^2*M^4 →
    ((E:ℝ)*M^40 ≤ L → ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ M^2 → Eq8 A N L l M n) →
    ((L:ℝ) < E*M^40 → B.natDegree/(2*(L:ℝ)^2*l)*M^202 ≤ 1) →
    ((L:ℝ) < E*M^40 → ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 6*M → Eq8 B N L l M n) → False := by
  intro M l hm he hL hl' ha' h8A hct h8B
  have hn : 0 < N := hr.2.2.1
  have hE : 0 < E := Nat.pos_of_ne_zero (by intro h;rw [hN,h,mul_zero] at hn;omega)
  have hp : p.Prime := hr.1
  have hk0 : 0 < k := hr.2.2.2.1
  have hH : 0 < H := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk;omega)
  have hl : 0 < l := by
    unfold l
    rw [log_pow]
    have hlog := log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    have : 0 < log (p:ℝ) := by linarith
    positivity
  have halpha : (L:ℝ) < E*M^40 := by
    by_cases hc : (L:ℝ) < E*M^40
    · exact hc
    have h8 := h8A (not_lt.mp hc)
    apply SmallWindow.ratio_lower hr ha hN hk hu (A.natDegree/(E:ℝ)) hm he hL hl'
      (by field_simp) ha' h8
    · intro n h1 _
      have h := nine hr ha hm h1
      rw [unit_offset hr ha hN hk hu,neg_mul,← sub_eq_add_neg] at h
      exact h
    · exact fun n h1 h2 => ten hr ha hN hk hm he hL hl' h1 h2 (h8 n h1 h2)
  have h8 := h8B halpha
  -- The last interval needs only the offset itself. Its representation
  -- as (δL-u)ℓ does not require any prior block selection.
  apply FinalWindow.last_contradiction hr hb hN hk hs (-(offset B)/l) 0
    (by linarith) hL hl' halpha (hct halpha) h8
  · intro n h1 _
    have ho : (0*(L:ℝ)- -(offset B)/l)*l = offset B := by field_simp;ring
    rw [ho]
    exact nine hr hb hm h1
  · intro n h1 h2
    exact ten hr hb hN hk hm he hL hl' h1 (h2.trans (by nlinarith)) (h8 n h1 h2)

#print axioms ten
#print axioms two_windows
end Trinomial.WindowBridge
