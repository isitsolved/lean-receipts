import Finite
import Clusters
import Middle

namespace IIS

/-- All assumptions concern the primes near k/2, independently of n. -/
def WindowInput (k : ℕ) : Prop :=
  ∃ x H p q r s t : ℕ, Windows k x H p q r s t ∧
    ∃ S : Finset ℕ, (∀ i ∈ S, Good k i ∧ x < i ∧ i ≤ x+H) ∧
        66*H^2 + 2*x < S.card*x

theorem of_windows {k n : ℕ} (hk : 239 ≤ k) (hn : 2*k ≤ n) (hn' : n < k^2)
    (win : WindowInput k) : Hit k n := by
  obtain ⟨x,H,p,q,r,s,t,w,S,hs,hm⟩ := win
  by_cases low : 7*n*H + 3*x*H < x^2
  · exact low_hit w hn (by exact_mod_cast low)
  by_cases high : 15*x*H < n
  · exact high_hit w (by exact_mod_cast high) hn'
  exact medium_hit w.half w.small (by have := w.half; omega)
    (by omega) (le_of_not_gt low) (le_of_not_gt high) S hs hm

/-- Explicit reduction. This is not an unconditional proof of Target. -/
theorem target_of_inputs
    (finiteRest : ∀ k n : ℕ, 1006 ≤ k → k < 600000000 → 2*k ≤ n → n < k^2 → Hit k n)
    (gaps400 : ∀ x : ℕ, 300000000 ≤ x → x < 10000000000 → Dense x 400)
    (gaps700 : ∀ x : ℕ, 10000000000 ≤ x → x < 2000000000000 → Dense x 700)
    (large : ∀ k : ℕ, 4000000000000 ≤ k → WindowInput k) : Target := by
  intro k n hk hn hn'
  by_cases b : k ≤ 1005
  · exact finite_range k n hk b hn hn'
  by_cases c : k < 600000000
  · exact finiteRest k n (by omega) c hn hn'
  by_cases d : k/2 < 10000000000
  · exact local_gaps hk hn hn' (by decide) (by norm_num; omega) (gaps400 _ (by omega) d)
  by_cases e : k/2 < 2000000000000
  · exact local_gaps hk hn hn' (by decide) (by norm_num; omega) (gaps700 _ (by omega) e)
  exact of_windows hk hn hn' (large k (by omega))

private def testPrime (p : ℕ) : Bool :=
  (List.range 100).all fun i =>
    (List.range 1000).all fun j => decide (p % (1000*i+j+2) ≠ 0)

private theorem testPrime_sound {p : ℕ} (lo : 2 ≤ p) (up : p < 100002^2)
    (h : testPrime p = true) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro m hm hq hd
  have hs : Nat.sqrt p < 100002 := Nat.sqrt_lt.mpr up
  have hi : (m-2)/1000 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have hj : (m-2)%1000 ∈ List.range 1000 := List.mem_range.mpr (by omega)
  unfold testPrime at h
  have v := List.all_eq_true.mp (List.all_eq_true.mp h _ hi) _ hj
  rw [show 1000*((m-2)/1000)+(m-2)%1000+2 = m by omega, decide_eq_true_eq] at v
  exact v (Nat.dvd_iff_mod_eq_zero.mp hd)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- A concrete four-prime certificate outside the small computed range. -/
theorem large_example (k n : ℕ) (hk : 19999997000 ≤ k) (hu : k ≤ 20000000037)
    (hn : 2*k ≤ n) (hn' : n < k^2) :
    ∃ p : ℕ, p.Prime ∧ k < 2*p ∧ p ≤ k ∧ p ∣ n.choose k := by
  have ga : Good k 10000000019 := ⟨testPrime_sound (by decide) (by decide) (by decide +kernel),by decide,by omega,by omega⟩
  have gf : Good k 10000000033 := ⟨testPrime_sound (by decide) (by decide) (by decide +kernel),by decide,by omega,by omega⟩
  have gb : Good k 10000000631 := ⟨testPrime_sound (by decide) (by decide) (by decide +kernel),by decide,by omega,by omega⟩
  have gc : Good k 10000001861 := ⟨testPrime_sound (by decide) (by decide) (by decide +kernel),by decide,by omega,by omega⟩
  have pb : Path k 10000000019 10000000033 10000000033 10000000631 :=
    .step .start (by decide) (by decide) (by decide) ga gf gb (by norm_num; omega)
  have pc : Path k 10000000019 10000000033 10000000631 10000001861 :=
    .step pb (by decide) (by decide) (by decide) gf gb gc (by norm_num; omega)
  exact chain_hit (a := 10000000019) (f := 10000000033) (b := 10000000631)
    (c := 10000001861) ⟨ga,gb,gc,by decide,by decide,by decide,by omega,
      ⟨_,pb⟩,⟨_,pc⟩,by norm_num; omega,by norm_num; omega⟩ hn hn'

#print axioms lucas_iff
#print axioms strip
#print axioms adjacent
#print axioms block
#print axioms count_bound
#print axioms of_windows
#print axioms target_of_inputs
#print axioms large_example
end IIS
