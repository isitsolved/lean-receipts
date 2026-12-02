import KatsumotoStrip

namespace Katsumoto

def frobenius (a b : ℕ) : ℤ := (a:ℤ)*b-a-b

def cut (n a b : ℕ) : ℤ := ((n:ℤ)+1)*((a:ℤ)+b)-(a:ℤ)*b

theorem coin_zero (a b : ℕ) : Coin a b 0 := ⟨0,0,by simp⟩

theorem coin_nonneg {a b : ℕ} {d : ℤ} (h : Coin a b d) : 0 ≤ d := by
  rcases h with ⟨s,t,rfl⟩; positivity

theorem coin_small {a b : ℕ} (hab : a ≤ b) {d : ℤ} (hd : 0 < d) (hda : d < a) :
    ¬ Coin a b d := by
  rintro ⟨s,t,he⟩
  have hs : s=0 := by
    by_contra! h
    have h1 : (1:ℤ) ≤ s := by omega
    nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg a),
      mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg t)]
  subst s
  have ht : t ≠ 0 := by rintro rfl; simp at he; omega
  have ht1 : (1:ℤ) ≤ t := by omega
  have hh : (a:ℤ) ≤ b := by exact_mod_cast hab
  simp at he
  nlinarith [mul_le_mul_of_nonneg_left ht1 (Int.natCast_nonneg b)]

private theorem not_frob {a b : ℕ} (hc : a.Coprime b) : ¬ Coin a b (frobenius a b) := by
  rintro ⟨s,t,h⟩
  apply hc.mul_add_mul_ne_mul (Nat.succ_ne_zero s) (Nat.succ_ne_zero t)
  zify
  unfold frobenius at h
  linarith only [h]

theorem coin_reflection {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (d : ℤ) :
    Coin a b (frobenius a b - d) ↔ ¬ Coin a b d := by
  constructor
  · rintro ⟨s,t,h⟩ ⟨u,v,h'⟩
    apply not_frob hc
    exact ⟨s+u,t+v,by push_cast; nlinarith⟩
  · intro h
    obtain ⟨s,t,hbez⟩ := hc.isCoprime
    let r : ℤ := (d*s) % b
    let q : ℤ := (d*s) / b
    let w : ℤ := d*t+(a:ℤ)*q
    have hbZ : (0:ℤ) < b := by exact_mod_cast hb
    have hr : 0 ≤ r := Int.emod_nonneg _ hbZ.ne'
    have hrlt : r < b := Int.emod_lt_of_pos _ hbZ
    have heq : d = (a:ℤ)*r+(b:ℤ)*w := by
      have hds : r + (b:ℤ)*q = d*s := Int.emod_add_mul_ediv _ _
      dsimp only [w]
      nlinarith [congrArg (fun u : ℤ => d*u) hbez,congrArg (fun u : ℤ => (a:ℤ)*u) hds]
    have hw : w < 0 := by
      by_contra! hw
      exact h ⟨r.toNat,w.toNat,by simpa [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hw] using heq⟩
    refine ⟨((b:ℤ)-1-r).toNat,(-1-w).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    unfold frobenius
    linarith only [heq]

theorem strip_gap {n x l : ℕ} (hl : 2 ≤ l) (hlo : n * Nat.fib l < x)
    (hhi : x ≤ n * Nat.fib (l+1)) :
    Reached n x ↔ ¬ Coin (Nat.fib l) (Nat.fib (l+1))
      ((x:ℤ)-cut n (Nat.fib l) (Nat.fib (l+1))) := by
  rw [strip hl hlo hhi, ←coin_reflection (Nat.fib_pos.mpr (by omega : 0 < l))
    (Nat.fib_pos.mpr (Nat.succ_pos l)) (Nat.fib_coprime_fib_succ l)]
  let a := Nat.fib l; let b := Nat.fib (l+1)
  change Coin a b ((n:ℤ)*(a+b)-x) ↔ Coin a b (frobenius a b-((x:ℤ)-cut n a b))
  rw [show frobenius a b-((x:ℤ)-cut n a b) = (n:ℤ)*((a:ℤ)+b)-x by unfold frobenius cut; ring]

private theorem coin_nonpos_iff {a b : ℕ} {d : ℤ} (hd : d ≤ 0) :
    ¬Coin a b d ↔ d < 0 := by
  constructor
  · rintro hh; by_contra! h; have : d=0 := by omega
    subst d; exact hh (coin_zero a b)
  · exact fun h hh => (not_lt_of_ge (coin_nonneg hh)) h

theorem critical {n x k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (ha : Nat.fib k ≤ n) (hb : n < Nat.fib (k+1)) (hlo : n*Nat.fib k < x)
    (hhi : (x:ℤ) ≤ cut n (Nat.fib k) (Nat.fib (k+1))) :
    Reached n x ↔ (x:ℤ) < cut n (Nat.fib k) (Nat.fib (k+1)) := by
  let a := Nat.fib k; let b := Nat.fib (k+1)
  change (x:ℤ) ≤ cut n a b at hhi
  change _ ↔ (x:ℤ) < cut n a b
  by_cases hfirst : x ≤ n*b
  · rw [strip_gap hk hlo hfirst, coin_nonpos_iff (by exact sub_nonpos.mpr hhi)]
    exact sub_neg
  have hindex : 3 ≤ k := by
    by_contra! hh
    have : k=2 := by omega
    subst k; norm_num [Nat.fib_add_two] at hb; omega
  have haf : 2 ≤ a := by exact Nat.fib_mono hindex
  have hba : a ≤ b := Nat.fib_mono (by omega)
  have hbb : b ≤ a+a := by
    rw [show b=Nat.fib (k-1)+a from Nat.fib_add_one (by omega)]
    exact Nat.add_le_add_right (Nat.fib_mono (by omega)) _
  have hA : (2:ℤ) ≤ a := by exact_mod_cast haf
  have hAB : (a:ℤ) ≤ b := by exact_mod_cast hba
  have hBA : (b:ℤ) ≤ a+a := by exact_mod_cast hbb
  have hNB : (n:ℤ) < b := by exact_mod_cast hb
  have hX : (n:ℤ)*b < x := by exact_mod_cast (lt_of_not_ge hfirst)
  have hF : Nat.fib (k+1+1)=a+b := Nat.fib_add_two
  have hnextend : x ≤ n * Nat.fib (k+1+1) := by
    rw [hF]; zify
    dsimp [cut] at hhi
    nlinarith [mul_nonneg (show 0 ≤ (a:ℤ)-1 by omega) (show 0 ≤ (b:ℤ)-2 by omega)]
  have hstrip := strip_gap (show 2 ≤ k+1 by omega) (lt_of_not_ge hfirst) hnextend
  change Reached n x ↔ ¬Coin b (Nat.fib (k+1+1)) ((x:ℤ)-cut n b (Nat.fib (k+1+1))) at hstrip
  rw [hF] at hstrip
  rw [hstrip]
  have hclose : (b:ℤ) ≤ n+2 := by
    by_contra! hfar
    unfold cut at hhi
    nlinarith [mul_nonneg (show 0 ≤ (b:ℤ)-n-3 by omega) (show 0 ≤ (a:ℤ) by omega)]
  by_cases he : (b:ℤ)=n+1
  · have hs : cut n b (a+b) = cut n a b := by unfold cut; push_cast; rw [he]; ring
    rw [hs,coin_nonpos_iff (sub_nonpos.mpr hhi)]; omega
  · have he' : (b:ℤ) = n+2 := by omega
    have hs : cut n b (a+b) = cut n a b-b := by unfold cut; push_cast; rw [he']; ring
    rw [hs]
    have hbase : cut n a b = (n:ℤ)*b+b-a := by unfold cut; rw [he']; ring
    constructor
    · rintro hh; by_contra! hg
      have hx : (x:ℤ)=cut n a b := by omega
      apply hh
      exact ⟨1,0,by rw [hx]; push_cast; ring⟩
    · intro h
      apply coin_small (Nat.le_add_left _ _) _ (by omega)
      omega

#print axioms critical
end Katsumoto
