import Units
import Multiples

/- Complete classification of the possible obstructions for one positive
   forbidden base. No finiteness or counting hypothesis is assumed. -/
namespace ForbiddenBase

private theorem impossible {h x y z : ℤ} (B : Trapped h x y z) : False := by
  by_cases h3 : h%3=0
  · exact B.divThree h3
  · exact B.unitCase h3

private theorem noBad {h n : ℤ} (B : Bad h n) (a b c d : ℤ)
    (he : a^2+b^2+c^2+d^2=n) : False := by
  by_cases fa : Free h a
  · by_cases fb : Free h b
    · by_cases fc : Free h c
      · by_cases fd : Free h d
        · exact B.block a b c d fa fb fc fd he
        · have := notFreeSq fd
          have p : Trapped h a b c := by
            unfold Trapped
            rwa [show h^2+a^2+b^2+c^2=n by omega]
          exact impossible p
      · have := notFreeSq fc
        have p : Trapped h a b d := by
          unfold Trapped
          rwa [show h^2+a^2+b^2+d^2=n by omega]
        exact impossible p
    · have := notFreeSq fb
      have p : Trapped h a c d := by
        unfold Trapped
        rwa [show h^2+a^2+c^2+d^2=n by omega]
      exact impossible p
  · have := notFreeSq fa
    have p : Trapped h b c d := by
      unfold Trapped
      rwa [show h^2+b^2+c^2+d^2=n by omega]
    exact impossible p

theorem primitiveComplete (h n : ℕ) (hh : 0<h) (hn : n%4≠0) (nb : ¬ Base h n) :
    Avoids h n := by
  by_contra bad
  have B : Bad (h:ℤ) (n:ℤ) := ⟨by omega,by omega,by simpa using nb,by simpa using bad⟩
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares n
  apply noBad B a b c d
  rw [← e]
  simp only [Int.natCast_add, Int.natCast_pow]

/-- Exact, pointwise obstruction list, consisting of 40 base pairs
    and simultaneous (2,4)-dilations from even base norms. -/
theorem classification (h n : ℕ) (hh : 0<h) :
    ¬ Avoids h n ↔ Obstruction h n :=
  reduction Nat.sum_four_squares primitiveComplete h n hh

/-- A positive base can be forbidden universally precisely when it is
    neither a power of 2 nor three times a power of 2, and is not 5. -/
theorem universal (h : ℕ) (hh : 0<h) :
    (∀ n : ℕ, Avoids h n) ↔
      (∀ k : ℕ, h ≠ 2^k) ∧ (∀ k : ℕ, h ≠ 3*2^k) ∧ h ≠ 5 := by
  constructor
  · intro all
    refine ⟨?_,?_,?_⟩
    · rintro k rfl
      exact powers_two k (all _)
    · rintro k rfl
      exact three_powers_two k (all _)
    · rintro rfl
      exact five (all _)
  · rintro ⟨p,q,r⟩ n
    by_contra hn
    rcases (classification h n hh).mp hn with b | ⟨a,m,k,b,hm,e,_⟩
    · have h0 := p 0
      have h1 := p 1
      have h3 := q 0
      rcases b with ⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩ <;> omega
    · rcases b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,b⟩
      · exact p k (by simpa using e)
      · exact p (k+1) (by rw [pow_succ,e,mul_comm])
      · exact q k e
      · simp only [blocked5,List.mem_singleton] at b
        omega

/-- The numerical sharp bound together with an equality witness. -/
theorem sharpBound :
    (∀ h n : ℕ, 0<h → ¬ Avoids h n → n ≤ 55*h^2) ∧ ¬ Avoids 1 55 := by
  have base : ∀ a b : ℕ, Base a b → b ≤ 55*a^2 := by
    rintro a b (⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩) <;>
      simp [blocked1,blocked2,blocked3,blocked5] at hb <;> omega
  refine ⟨?_,extreme1⟩
  intro h n hh bad
  rcases (classification h n hh).mp bad with b|⟨a,m,k,b,_,rfl,rfl⟩
  · exact base h n b
  have step := Nat.mul_le_mul_right (4^k) (base a m b)
  rw [mul_pow,← pow_mul, Nat.mul_comm k 2,pow_mul]
  simpa [mul_assoc] using step

/-- On bases h >= 2 the optimal constant is smaller. It is attained
    already for h=2 and repeatedly along its dyadic dilations. -/
theorem sharpBoundTwo :
    (∀ h n : ℕ, 2≤h → ¬ Avoids h n → n ≤ 46*h^2) ∧ ¬ Avoids 2 184 := by
  have base : ∀ a b : ℕ, Base a b → (2≤a ∨ b%2=0) → b ≤ 46*a^2 := by
    rintro a b (⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩) p <;>
      simp [blocked1,blocked2,blocked3,blocked5] at hb <;> omega
  refine ⟨?_,powers_two 1⟩
  intro h n hh bad
  rcases (classification h n (by omega)).mp bad with b|⟨a,m,k,b,hm,rfl,rfl⟩
  · exact base h n b (Or.inl hh)
  have step := Nat.mul_le_mul_right (4^k) (base a m b (Or.inr hm))
  rw [mul_pow,← pow_mul, Nat.mul_comm k 2,pow_mul]
  simpa [mul_assoc] using step

#print axioms sharpBoundTwo
#print axioms classification
#print axioms universal
#print axioms sharpBound
end ForbiddenBase
