import B26.TwoHoles
import B26.Six

/-! The first remaining dimension. The conjectured constants only
depend on the unordered triple of cut, complementary cut and holes. -/
namespace B26.Fock
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def Triple (ι : Type*) [Fintype ι] [LinearOrder ι] (p q r : ℕ) : Prop :=
  Bound ι p q (yang (p/2) (q/2) (r/2))

variable {p q r m n K : ℕ}

theorem Triple.swap (h : Triple ι p q r) : Triple ι q p r := by
  unfold Triple
  rw [yang_swap]
  exact Bound.swap h

theorem Triple.cycle (h : Triple ι p q r) (hd : Fintype.card ι = p+q+r) :
    Triple ι r p q := by
  unfold Triple
  rw [yang_cycle]
  exact Bound.cycle h (by omega) (yang_pos ..).le

theorem triple_iff (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ↔ Triple ι K (2*n-K) (Fintype.card ι - 2*n) := by
  rw [← yang_catalogue hn hk,Triple,hd,show (2*m-2*n)/2=m-n by omega]
  conv_lhs => arg 2; rw [show 2*n = K+(2*n-K) by omega]
  exact density_iff (yang_pos ..).le

theorem triple_low (hd : Fintype.card ι = p+q+r) (he : Fintype.card ι = 2*m)
    (hp : p ≤ 2) : Triple ι p q r := by
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · simpa [Triple,yang_choose] using (empty_bound (ι:=ι) q)
  · simpa [Triple,yang_choose] using (pauli (ι:=ι) q)
  · exact pair_any hd (by omega)

theorem triple_six (hd : Fintype.card ι = 3+3+r) (he : Fintype.card ι = 2*m) :
    Triple ι 3 3 r := by
  have h := (triple_iff he (by omega : 3 ≤ m) (by decide : 3 ≤ 2*3)).mp
    (yang_six he (by omega))
  rw [show Fintype.card ι - 2*3 = r by omega] at h
  exact h

theorem triple_known (hd : Fintype.card ι = p+q+r) (he : Fintype.card ι = 2*m)
    (h : p ≤ 2 ∨ q ≤ 2 ∨ r ≤ 2 ∨ p+q ≤ 6 ∨ q+r ≤ 6 ∨ r+p ≤ 6) : Triple ι p q r := by
  by_cases hp : p ≤ 2
  · exact triple_low hd he hp
  by_cases hq : q ≤ 2
  · exact (triple_low (ι:=ι) (p:=q) (q:=p) (r:=r) (by omega) he hq).swap
  by_cases hr : r ≤ 2
  · exact (triple_low (ι:=ι) (p:=r) (q:=p) (r:=q) (by omega) he hr).swap.cycle (by omega) |>.swap
  rcases (show p=3 ∧ q=3 ∨ q=3 ∧ r=3 ∨ r=3 ∧ p=3 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact triple_six hd he
  · exact (triple_six (ι:=ι) (r:=p) (by omega) he).cycle (by omega)
  · exact ((triple_six (ι:=ι) (r:=q) (by omega) he).cycle (by omega)).swap

/-- Uniform in all three parameters, including the endpoint cuts. -/
theorem all_through_ten (hd : Fintype.card ι = 2*m) (hm : m ≤ 5) (hn : n ≤ m)
    (hk : K ≤ 2*n) : DensityBound ι (2*n) K (catalogue m n K) := by
  apply (triple_iff hd hn hk).mpr
  exact triple_known (by omega) hd (by omega)

theorem eight_ten (hd : Fintype.card ι = 10) : DensityBound ι 8 3 (3/2) := by
  have hc : catalogue 5 4 3 = 3/2 := by norm_num [catalogue]
  rw [← hc]
  exact two_holes (m:=5) (n:=4) hd rfl (by decide)

/-- A single scalar inequality is equivalent to the complete upper
bound in twelve orbitals, over all even particle counts and cuts. -/
theorem twelve_iff (hd : Fintype.card ι = 12) :
    (∀ n K : ℕ, n ≤ 6 → K ≤ 2*n → DensityBound ι (2*n) K (catalogue 6 n K)) ↔
      DensityBound ι 8 3 (9/5) := by
  have he : Fintype.card ι = 2*6 := hd
  have hc : catalogue 6 4 3 = 9/5 := by norm_num [catalogue]
  rw [← hc]
  constructor
  · exact fun h => h 4 3 (by decide) (by decide)
  intro h n K hn hk
  by_cases a : K ≤ 2 ∨ 2*n-K ≤ 2 ∨ 12-2*n ≤ 2 ∨ K+(2*n-K) ≤ 6 ∨
      (2*n-K)+(12-2*n) ≤ 6 ∨ (12-2*n)+K ≤ 6
  · exact (triple_iff he hn hk).mpr (triple_known (by omega) he (by omega))
  have h4 : n = 4 := by omega
  subst n
  rcases (show K=3 ∨ K=4 ∨ K=5 by omega) with rfl|rfl|rfl
  · exact h
  · exact density_step (k:=2) he hn (by decide) (by decide) h
  · exact (triple_iff he hn hk).mpr ((triple_iff he hn (by decide : 3 ≤ 2*4)).mp h).swap

end
end B26.Fock
