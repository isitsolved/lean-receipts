import FinitenessFrontier

/-! Pick the shorter side inside Lean. Only the original unit-at-one
factor and its local trace data enter the final inequality. -/
noncomputable section
open Polynomial Real Trinomial.WildBlock
namespace Trinomial.FiniteApplication
variable {p N k E L H u : ℕ} {s : ℤ} {A : ℤ[X]}

def shortDegree (N a : ℕ) : ℕ := min a (N+1-a)

lemma choose_shorter (_hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N = L*E) (hk : k = L*H)
    (hu0 : 0 < u) (huL : u < L) (hd : A.natDegree = u*E)
    (hc : (p:ℤ)^H ∣ (L:ℤ)*dint A 1-u) :
    ∃ B, Selected p s N k A B L E H u ∧ B.natDegree = shortDegree N A.natDegree := by
  have h1 : E ≤ A.natDegree := by rw [hd];exact Nat.le_mul_of_pos_left E hu0
  have h2 := Nat.mul_le_mul_right E (show u+1 ≤ L from huL)
  rw [Nat.succ_mul,← hd,← hN] at h2
  unfold shortDegree
  by_cases hs : A.natDegree ≤ N+1-A.natDegree
  · exact ⟨A,⟨⟨ha,hu,ha,hN,hk,hu0,huL,h1,hc⟩,by omega,by omega⟩,(min_eq_left hs).symm⟩
  obtain ⟨B,hb⟩ := ha.dvd
  obtain ⟨hm,hdeg⟩ := triZ_data p s N k
  rw [hb] at hm hdeg
  have hbm := ha.monic.of_mul_monic_left hm
  rw [natDegree_mul ha.monic.ne_zero hbm.ne_zero] at hdeg
  have ht := ha.small
  have hpos := ha.pos
  have hB : Side p s N k B := ⟨hbm,by omega,by omega,⟨A,hb.trans (mul_comm A B)⟩⟩
  exact ⟨B,⟨⟨ha,hu,hB,hN,hk,hu0,huL,by omega,hc⟩,by omega,by omega⟩,by omega⟩

def mass (N p L H a : ℕ) : ℝ :=
  shortDegree N a/(2*(L:ℝ)^2*log ((p:ℝ)^H))*Mlog N^202

theorem mass_lower (hr : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (ha : Side p s N k A) (hu : (A.eval 1).natAbs = 1)
    (hN : N = L*E) (hk : k = L*H) (hu0 : 0 < u) (huL : u < L)
    (hd : A.natDegree = u*E) (hc : (p:ℤ)^H ∣ (L:ℤ)*dint A 1-u) :
    (L:ℝ) < E*Mlog N^40 ∧ 1 < mass N p L H A.natDegree := by
  obtain ⟨B,f,hb⟩ := choose_shorter hr ha hu hN hk hu0 huL hd hc
  have hh := ratio_and_mass hr hm f
  rwa [ct,hb] at hh

/-- Trace expansions are still hypotheses here. From those identities
we obtain the actual first congruence, select the shorter side and
supply the Fourier estimates in the two windows. -/
theorem expansions_to_mass {K : Type*} [Field K] [CharZero K] [UniformSpace K]
    [IsUniformAddGroup K] [CompleteSpace K] (w : AddValuation K (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (ha : Side p s N k A) (hu : (A.eval 1).natAbs = 1)
    (hv : w p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hN : N = L*E)
    (hk : k = L*H) (he : 1 < E)
    (hbase : ∀ U ∈ nhds (0:K), ∃ r : ℕ, {x : K | ↑(r:ℚ) ≤ w x} ⊆ U)
    (hball : ∀ r : ℕ, {x : K | ↑(r:ℚ) ≤ w x} ∈ nhds (0:K))
    {J : Finset K} (hz : ∀ ζ ∈ J, ζ^L = -(s:K))
    (h0 : 0 < J.card) (hul : J.card < L) (hd : A.natDegree = J.card*E)
    (h3 : ∀ n, 1 ≤ n → n < E → (sint A n:K) = ∑' i, seriesTerm p H n
      (labelTerm J (blockCoefficient K L) E (-(n:ℤ))) i)
    (h4 : ∀ n, 1 ≤ n → n < E → ∃ x : ℚ, inverseTrace (cpoly A).roots n = (x:ℂ) ∧
      -(x:K) = (J.card:K)/L + ∑' i, seriesTerm p H n
        (labelTerm J (blockCoefficient K L) E n) i) :
    (L:ℝ) < E*Mlog N^40 ∧ 1 < mass N p L H A.natDegree := by
  have h := local_trace_bounds w hr ha hv hh hl hN he hbase hball hz h0 hul h3 h4
  exact mass_lower hr hm ha hu hN hk h0 hul hd (h.1 1 le_rfl he).2.2

/-- Open input for the unbounded theorem, expressed without B or real
trace errors. It has not been proved in this release. -/
def blocks_and_upper : Prop :=
  ∃ cutoff : ℕ, ∀ p s N k, cutoff ≤ N → (p,s,N,k) ∈ remaining → 2*k < N →
    ∃ (A : ℤ[X]) (L E H u : ℕ),
      Side p s N k A ∧ (A.eval 1).natAbs = 1 ∧
      N=L*E ∧ k=L*H ∧ 0 < u ∧ u < L ∧ A.natDegree = u*E ∧
      (p:ℤ)^H ∣ (L:ℤ)*dint A 1-u ∧
      ((L:ℝ) < E*Mlog N^40 → mass N p L H A.natDegree ≤ 1)

theorem finite_of_blocks_and_upper (h : blocks_and_upper) : remaining.Finite := by
  apply finite_of_selection_and_decay
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro p s N k hn hr hs
  obtain ⟨A,L,E,H,u,ha,hu,hN,hk,h0,huL,hd,ht,hl⟩ := hc p s N k hn hr hs
  obtain ⟨B,hb,he⟩ := choose_shorter hr ha hu hN hk h0 huL hd ht
  refine ⟨A,B,L,E,H,u,hb,?_⟩
  rw [ct,he]
  exact hl

theorem original_of_blocks_and_upper (h : blocks_and_upper) : counterexamples.Finite :=
  finite_counterexamples (finite_of_blocks_and_upper h)

#print axioms choose_shorter
#print axioms mass_lower
#print axioms expansions_to_mass
#print axioms finite_of_blocks_and_upper
#print axioms original_of_blocks_and_upper
end Trinomial.FiniteApplication
