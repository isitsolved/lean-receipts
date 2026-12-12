import IIS

namespace IIS

/-- Candidate n are reconstructed from their next multiple of a. -/
def checkBlock (K U a : ℕ) (ps : List ℕ) : Bool :=
  (List.range (U^2 / a + 1)).all fun i =>
    (List.range (2*a-K)).all fun j =>
      let n := a * (i+1) - (j+1)
      decide (n < 2*K) || ps.any (fun p => decide (n % p < K-p))

theorem block {K U a k n : ℕ} {ps : List ℕ}
    (ha : a.Prime) (h1 : a ≤ K) (h2 : U < 2*a)
    (good : ∀ p ∈ ps, Nat.Prime p ∧ a ≤ p ∧ p ≤ K)
    (h : checkBlock K U a ps = true)
    (hk : K ≤ k) (hu : k ≤ U) (hn : 2*k ≤ n) (hn' : n < k^2) : Hit k n := by
  by_contra bad
  obtain ⟨hl,ht⟩ := strip bad ha (by omega) (by omega)
  have hm : n / a ∈ List.range (U^2 / a + 1) := by
    apply List.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hn'.le.trans (by gcongr)))
  let j := a * (n/a+1) - n - 1
  have hc : (↑(a * (n/a+1)) : ℤ) = (a : ℤ) * ((n / a : ℕ) + 1 : ℤ) := by push_cast; rfl
  have hj : j ∈ List.range (2*a-K) := by
    apply List.mem_range.mpr
    dsimp [j]
    omega
  have hj' : a * (n/a+1) - (j+1) = n := by dsimp [j]; omega
  unfold checkBlock at h
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ hm) _ hj
  simp only [hj', Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  rcases ok with small | ⟨p,hp,hs⟩
  · omega
  obtain ⟨hp', hp1, hp2⟩ := good p hp
  exact bad ⟨p,hp',by omega,by omega,units hp' (by omega) (by omega) (by omega)⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000


private theorem block_239 (k n : ℕ) (hk : 239 ≤ k) (hu : k ≤ 253) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 127) (ps := [131,137,139,149,151,157,163,167,173,179,181,191,193,197,199])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_254 (k n : ℕ) (hk : 254 ≤ k) (hu : k ≤ 261) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 131) (ps := [137,139,149,151])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_262 (k n : ℕ) (hk : 262 ≤ k) (hu : k ≤ 273) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 137) (ps := [139,149,151,157,163,167])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_274 (k n : ℕ) (hk : 274 ≤ k) (hu : k ≤ 277) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 139) (ps := [149,151,157,163,167])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_278 (k n : ℕ) (hk : 278 ≤ k) (hu : k ≤ 297) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 149) (ps := [151,157,163,167,173,179,181,191,193])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_298 (k n : ℕ) (hk : 298 ≤ k) (hu : k ≤ 301) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 151) (ps := [157,163,167,173])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_302 (k n : ℕ) (hk : 302 ≤ k) (hu : k ≤ 313) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 157) (ps := [163,167,173,179])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_314 (k n : ℕ) (hk : 314 ≤ k) (hu : k ≤ 325) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 163) (ps := [167,173,179,181,191])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_326 (k n : ℕ) (hk : 326 ≤ k) (hu : k ≤ 333) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 167) (ps := [173,179,181,191,193])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_334 (k n : ℕ) (hk : 334 ≤ k) (hu : k ≤ 345) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 173) (ps := [179,181,191,193,197,199,211])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_346 (k n : ℕ) (hk : 346 ≤ k) (hu : k ≤ 357) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 179) (ps := [181,191,193,197,199])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_358 (k n : ℕ) (hk : 358 ≤ k) (hu : k ≤ 361) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 181) (ps := [191,193,197,199,211,223])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_362 (k n : ℕ) (hk : 362 ≤ k) (hu : k ≤ 381) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 191) (ps := [193,197,199,211,223])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_382 (k n : ℕ) (hk : 382 ≤ k) (hu : k ≤ 385) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 193) (ps := [197,199,211])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_386 (k n : ℕ) (hk : 386 ≤ k) (hu : k ≤ 393) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 197) (ps := [199,211,223,227,229])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_394 (k n : ℕ) (hk : 394 ≤ k) (hu : k ≤ 397) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 199) (ps := [211,223,227,229,233])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_398 (k n : ℕ) (hk : 398 ≤ k) (hu : k ≤ 421) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 211) (ps := [223,227,229,233,239,241,251])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_422 (k n : ℕ) (hk : 422 ≤ k) (hu : k ≤ 445) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 223) (ps := [227,229,233,239,241])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_446 (k n : ℕ) (hk : 446 ≤ k) (hu : k ≤ 453) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 227) (ps := [229,233,239])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_454 (k n : ℕ) (hk : 454 ≤ k) (hu : k ≤ 457) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 229) (ps := [233,239,241])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_458 (k n : ℕ) (hk : 458 ≤ k) (hu : k ≤ 465) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 233) (ps := [239,241,251])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_466 (k n : ℕ) (hk : 466 ≤ k) (hu : k ≤ 477) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 239) (ps := [241,251,257,263])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_478 (k n : ℕ) (hk : 478 ≤ k) (hu : k ≤ 481) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 241) (ps := [251,257,263,269])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_482 (k n : ℕ) (hk : 482 ≤ k) (hu : k ≤ 501) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 251) (ps := [257,263,269,271,277,281,283])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_502 (k n : ℕ) (hk : 502 ≤ k) (hu : k ≤ 513) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 257) (ps := [263,269,271,277])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_514 (k n : ℕ) (hk : 514 ≤ k) (hu : k ≤ 525) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 263) (ps := [269,271,277])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_526 (k n : ℕ) (hk : 526 ≤ k) (hu : k ≤ 537) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 269) (ps := [271,277,281,283])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_538 (k n : ℕ) (hk : 538 ≤ k) (hu : k ≤ 541) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 271) (ps := [277,281,283])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_542 (k n : ℕ) (hk : 542 ≤ k) (hu : k ≤ 553) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 277) (ps := [281,283,293,307])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_554 (k n : ℕ) (hk : 554 ≤ k) (hu : k ≤ 561) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 281) (ps := [283,293,307,311])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_562 (k n : ℕ) (hk : 562 ≤ k) (hu : k ≤ 565) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 283) (ps := [293,307,311,313])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_566 (k n : ℕ) (hk : 566 ≤ k) (hu : k ≤ 585) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 293) (ps := [307,311,313,317,331,337,347])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_586 (k n : ℕ) (hk : 586 ≤ k) (hu : k ≤ 613) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 307) (ps := [311,313,317,331,337,347])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_614 (k n : ℕ) (hk : 614 ≤ k) (hu : k ≤ 621) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 311) (ps := [313,317,331])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_622 (k n : ℕ) (hk : 622 ≤ k) (hu : k ≤ 625) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 313) (ps := [317,331,337,347])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_626 (k n : ℕ) (hk : 626 ≤ k) (hu : k ≤ 633) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 317) (ps := [331,337,347,349,353])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_634 (k n : ℕ) (hk : 634 ≤ k) (hu : k ≤ 661) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 331) (ps := [337,347,349,353,359,367])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_662 (k n : ℕ) (hk : 662 ≤ k) (hu : k ≤ 673) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 337) (ps := [347,349,353,359])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_674 (k n : ℕ) (hk : 674 ≤ k) (hu : k ≤ 693) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 347) (ps := [349,353,359,367])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_694 (k n : ℕ) (hk : 694 ≤ k) (hu : k ≤ 697) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 349) (ps := [353,359,367])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_698 (k n : ℕ) (hk : 698 ≤ k) (hu : k ≤ 705) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 353) (ps := [359,367,373,379])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_706 (k n : ℕ) (hk : 706 ≤ k) (hu : k ≤ 717) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 359) (ps := [367,373,379,383])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_718 (k n : ℕ) (hk : 718 ≤ k) (hu : k ≤ 733) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 367) (ps := [373,379,383])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_734 (k n : ℕ) (hk : 734 ≤ k) (hu : k ≤ 745) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 373) (ps := [379,383,389,397])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_746 (k n : ℕ) (hk : 746 ≤ k) (hu : k ≤ 757) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 379) (ps := [383,389,397])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_758 (k n : ℕ) (hk : 758 ≤ k) (hu : k ≤ 765) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 383) (ps := [389,397,401,409])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_766 (k n : ℕ) (hk : 766 ≤ k) (hu : k ≤ 777) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 389) (ps := [397,401,409,419])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_778 (k n : ℕ) (hk : 778 ≤ k) (hu : k ≤ 793) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 397) (ps := [401,409,419])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_794 (k n : ℕ) (hk : 794 ≤ k) (hu : k ≤ 801) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 401) (ps := [409,419,421])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_802 (k n : ℕ) (hk : 802 ≤ k) (hu : k ≤ 817) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 409) (ps := [419,421,431,433])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_818 (k n : ℕ) (hk : 818 ≤ k) (hu : k ≤ 837) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 419) (ps := [421,431,433,439])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_838 (k n : ℕ) (hk : 838 ≤ k) (hu : k ≤ 841) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 421) (ps := [431,433,439])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_842 (k n : ℕ) (hk : 842 ≤ k) (hu : k ≤ 861) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 431) (ps := [433,439,443,449])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_862 (k n : ℕ) (hk : 862 ≤ k) (hu : k ≤ 865) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 433) (ps := [439,443,449,457])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_866 (k n : ℕ) (hk : 866 ≤ k) (hu : k ≤ 877) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 439) (ps := [443,449,457])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_878 (k n : ℕ) (hk : 878 ≤ k) (hu : k ≤ 885) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 443) (ps := [449,457,461])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_886 (k n : ℕ) (hk : 886 ≤ k) (hu : k ≤ 897) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 449) (ps := [457,461,463,467])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_898 (k n : ℕ) (hk : 898 ≤ k) (hu : k ≤ 913) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 457) (ps := [461,463,467,479])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_914 (k n : ℕ) (hk : 914 ≤ k) (hu : k ≤ 921) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 461) (ps := [463,467,479])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_922 (k n : ℕ) (hk : 922 ≤ k) (hu : k ≤ 925) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 463) (ps := [467,479,487])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_926 (k n : ℕ) (hk : 926 ≤ k) (hu : k ≤ 933) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 467) (ps := [479,487,491])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_934 (k n : ℕ) (hk : 934 ≤ k) (hu : k ≤ 957) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 479) (ps := [487,491,499,503,509])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_958 (k n : ℕ) (hk : 958 ≤ k) (hu : k ≤ 973) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 487) (ps := [491,499,503,509])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_974 (k n : ℕ) (hk : 974 ≤ k) (hu : k ≤ 981) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 491) (ps := [499,503,509])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_982 (k n : ℕ) (hk : 982 ≤ k) (hu : k ≤ 997) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 499) (ps := [503,509,521])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

private theorem block_998 (k n : ℕ) (hk : 998 ≤ k) (hu : k ≤ 1005) (hn : 2*k ≤ n)
    (hn' : n < k^2) : Hit k n :=
  block (a := 503) (ps := [509,521,523])
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hk hu hn hn'

theorem finite_range (k n : ℕ) (hk : 239 ≤ k) (hu : k ≤ 1005) (hn : 2*k ≤ n)
    (hn' : n < k^2) :
    ∃ p : ℕ, p.Prime ∧ k < 2*p ∧ p ≤ k ∧ p ∣ n.choose k := by
  by_cases hi239 : k ≤ 253
  · exact block_239 k n (by omega) hi239 hn hn'
  by_cases hi254 : k ≤ 261
  · exact block_254 k n (by omega) hi254 hn hn'
  by_cases hi262 : k ≤ 273
  · exact block_262 k n (by omega) hi262 hn hn'
  by_cases hi274 : k ≤ 277
  · exact block_274 k n (by omega) hi274 hn hn'
  by_cases hi278 : k ≤ 297
  · exact block_278 k n (by omega) hi278 hn hn'
  by_cases hi298 : k ≤ 301
  · exact block_298 k n (by omega) hi298 hn hn'
  by_cases hi302 : k ≤ 313
  · exact block_302 k n (by omega) hi302 hn hn'
  by_cases hi314 : k ≤ 325
  · exact block_314 k n (by omega) hi314 hn hn'
  by_cases hi326 : k ≤ 333
  · exact block_326 k n (by omega) hi326 hn hn'
  by_cases hi334 : k ≤ 345
  · exact block_334 k n (by omega) hi334 hn hn'
  by_cases hi346 : k ≤ 357
  · exact block_346 k n (by omega) hi346 hn hn'
  by_cases hi358 : k ≤ 361
  · exact block_358 k n (by omega) hi358 hn hn'
  by_cases hi362 : k ≤ 381
  · exact block_362 k n (by omega) hi362 hn hn'
  by_cases hi382 : k ≤ 385
  · exact block_382 k n (by omega) hi382 hn hn'
  by_cases hi386 : k ≤ 393
  · exact block_386 k n (by omega) hi386 hn hn'
  by_cases hi394 : k ≤ 397
  · exact block_394 k n (by omega) hi394 hn hn'
  by_cases hi398 : k ≤ 421
  · exact block_398 k n (by omega) hi398 hn hn'
  by_cases hi422 : k ≤ 445
  · exact block_422 k n (by omega) hi422 hn hn'
  by_cases hi446 : k ≤ 453
  · exact block_446 k n (by omega) hi446 hn hn'
  by_cases hi454 : k ≤ 457
  · exact block_454 k n (by omega) hi454 hn hn'
  by_cases hi458 : k ≤ 465
  · exact block_458 k n (by omega) hi458 hn hn'
  by_cases hi466 : k ≤ 477
  · exact block_466 k n (by omega) hi466 hn hn'
  by_cases hi478 : k ≤ 481
  · exact block_478 k n (by omega) hi478 hn hn'
  by_cases hi482 : k ≤ 501
  · exact block_482 k n (by omega) hi482 hn hn'
  by_cases hi502 : k ≤ 513
  · exact block_502 k n (by omega) hi502 hn hn'
  by_cases hi514 : k ≤ 525
  · exact block_514 k n (by omega) hi514 hn hn'
  by_cases hi526 : k ≤ 537
  · exact block_526 k n (by omega) hi526 hn hn'
  by_cases hi538 : k ≤ 541
  · exact block_538 k n (by omega) hi538 hn hn'
  by_cases hi542 : k ≤ 553
  · exact block_542 k n (by omega) hi542 hn hn'
  by_cases hi554 : k ≤ 561
  · exact block_554 k n (by omega) hi554 hn hn'
  by_cases hi562 : k ≤ 565
  · exact block_562 k n (by omega) hi562 hn hn'
  by_cases hi566 : k ≤ 585
  · exact block_566 k n (by omega) hi566 hn hn'
  by_cases hi586 : k ≤ 613
  · exact block_586 k n (by omega) hi586 hn hn'
  by_cases hi614 : k ≤ 621
  · exact block_614 k n (by omega) hi614 hn hn'
  by_cases hi622 : k ≤ 625
  · exact block_622 k n (by omega) hi622 hn hn'
  by_cases hi626 : k ≤ 633
  · exact block_626 k n (by omega) hi626 hn hn'
  by_cases hi634 : k ≤ 661
  · exact block_634 k n (by omega) hi634 hn hn'
  by_cases hi662 : k ≤ 673
  · exact block_662 k n (by omega) hi662 hn hn'
  by_cases hi674 : k ≤ 693
  · exact block_674 k n (by omega) hi674 hn hn'
  by_cases hi694 : k ≤ 697
  · exact block_694 k n (by omega) hi694 hn hn'
  by_cases hi698 : k ≤ 705
  · exact block_698 k n (by omega) hi698 hn hn'
  by_cases hi706 : k ≤ 717
  · exact block_706 k n (by omega) hi706 hn hn'
  by_cases hi718 : k ≤ 733
  · exact block_718 k n (by omega) hi718 hn hn'
  by_cases hi734 : k ≤ 745
  · exact block_734 k n (by omega) hi734 hn hn'
  by_cases hi746 : k ≤ 757
  · exact block_746 k n (by omega) hi746 hn hn'
  by_cases hi758 : k ≤ 765
  · exact block_758 k n (by omega) hi758 hn hn'
  by_cases hi766 : k ≤ 777
  · exact block_766 k n (by omega) hi766 hn hn'
  by_cases hi778 : k ≤ 793
  · exact block_778 k n (by omega) hi778 hn hn'
  by_cases hi794 : k ≤ 801
  · exact block_794 k n (by omega) hi794 hn hn'
  by_cases hi802 : k ≤ 817
  · exact block_802 k n (by omega) hi802 hn hn'
  by_cases hi818 : k ≤ 837
  · exact block_818 k n (by omega) hi818 hn hn'
  by_cases hi838 : k ≤ 841
  · exact block_838 k n (by omega) hi838 hn hn'
  by_cases hi842 : k ≤ 861
  · exact block_842 k n (by omega) hi842 hn hn'
  by_cases hi862 : k ≤ 865
  · exact block_862 k n (by omega) hi862 hn hn'
  by_cases hi866 : k ≤ 877
  · exact block_866 k n (by omega) hi866 hn hn'
  by_cases hi878 : k ≤ 885
  · exact block_878 k n (by omega) hi878 hn hn'
  by_cases hi886 : k ≤ 897
  · exact block_886 k n (by omega) hi886 hn hn'
  by_cases hi898 : k ≤ 913
  · exact block_898 k n (by omega) hi898 hn hn'
  by_cases hi914 : k ≤ 921
  · exact block_914 k n (by omega) hi914 hn hn'
  by_cases hi922 : k ≤ 925
  · exact block_922 k n (by omega) hi922 hn hn'
  by_cases hi926 : k ≤ 933
  · exact block_926 k n (by omega) hi926 hn hn'
  by_cases hi934 : k ≤ 957
  · exact block_934 k n (by omega) hi934 hn hn'
  by_cases hi958 : k ≤ 973
  · exact block_958 k n (by omega) hi958 hn hn'
  by_cases hi974 : k ≤ 981
  · exact block_974 k n (by omega) hi974 hn hn'
  by_cases hi982 : k ≤ 997
  · exact block_982 k n (by omega) hi982 hn hn'
  exact block_998 k n (by omega) hu hn hn'
#print axioms finite_range
end IIS

