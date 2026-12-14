import RowLift8
import RankPeriod8Selected
import RieszOrder8Selected

/-! §4–8. Fix the shorter of the two actual factors just once, preserving
the modular data for every subsequent window. -/
noncomputable section
open Polynomial Real Trinomial.RowDerivative Trinomial.PeriodTwelve.RankEight
namespace Trinomial.FiniteApplication
variable {p N k L E H u v : ℕ} {s δ b : ℤ} {A B : ℤ[X]}

structure ShortRows (p : ℕ) (s : ℤ) (N k : ℕ) (A W : ℤ[X]) (L E H u : ℕ) (δ b : ℤ) :
    Prop extends Selected p s N k A W L E H u where
  coprime : IsCoprime ((p:ℤ)^H) (L:ℤ)
  same : W.natDegree = shortDegree N A.natDegree
  sums : ∀ n, 0 < n → n < E →
    inverseTrace (cpoly W).roots n = (tint W n:ℂ) ∧
    (p:ℤ)^H ∣ sint W n - δ ∧ (p:ℤ)^H ∣ (L:ℤ)*dint W n-b

lemma RowPair.shorter (hr : (p,s,N,k) ∈ remaining) (ht : ¬p ∣ L)
    (f : RowPair p s N k A B L E H u v) :
    ∃ W δ b, ShortRows p s N k A W L E H u δ b := by
  have hc : IsCoprime ((p:ℤ)^H) (L:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
    exact ((show p.Prime from hr.1).coprime_iff_not_dvd.mpr ht).pow_left _
  have hu : u < L := by rw [f.count];exact Nat.lt_add_of_pos_right f.second
  have hd := (triZ_data p s N k).2
  rw [f.product,natDegree_mul f.left.monic.ne_zero f.right.monic.ne_zero] at hd
  have h1 : E ≤ A.natDegree := by rw [f.degA];exact Nat.le_mul_of_pos_right _ f.first
  have h2 : E ≤ B.natDegree := by
    rw [f.degB];exact (Nat.le_mul_of_pos_right _ f.second).trans (Nat.le_succ _)
  by_cases h : A.natDegree ≤ B.natDegree
  · refine ⟨A,0,u,⟨⟨f.left,f.unit,f.left,f.splitN,f.splitk,f.first,hu,h1,
      (f.congruences hr).2⟩,by omega,by omega⟩,hc,by unfold shortDegree;omega,?_⟩
    intro n hn hl
    rw [sub_zero]
    exact f.all_congruences hr hn hl
  · exact ⟨B,1,v,⟨⟨f.left,f.unit,f.right,f.splitN,f.splitk,f.first,hu,h2,
      (f.congruences hr).2⟩,by omega,by omega⟩,hc,by unfold shortDegree;omega,
      fun _ hn hl => f.other_congruences hr hn hl⟩

lemma ShortRows.window {J : ℕ} (hr : (p,s,N,k) ∈ remaining)
    (f : ShortRows p s N k A B L E H u δ b) (hw : k*J < N) :
    J < E ∧
    (∀ n, 1 ≤ n → n ≤ J → (p:ℤ)^H ∣ sint B n - δ) ∧
    (∀ n, 1 ≤ n → n ≤ J → (p:ℤ)^H ∣ (L:ℤ)*dint B n-b) := by
  have hk : 0 < k := hr.2.2.2.1
  have hH : 0 < H := Nat.pos_of_mul_pos_left (hk.trans_eq f.splitk)
  have hj : J < E := by
    have hh : L*J ≤ k*J := Nat.mul_le_mul_right J
      (by rw [f.splitk];exact Nat.le_mul_of_pos_right _ hH)
    exact Nat.lt_of_mul_lt_mul_left ((hh.trans_lt hw).trans_eq f.splitN)
  exact ⟨hj,fun _ hn hl => (f.sums _ hn (hl.trans_lt hj)).2.1,
    fun _ hn hl => (f.sums _ hn (hl.trans_lt hj)).2.2⟩

theorem ShortRows.lower (hr : (p,s,N,k) ∈ remaining)
    (f : ShortRows p s N k A B L E H u δ b) (hm : 100000000 ≤ Mlog N) :
    1 < traceScale N L (log ((p:ℝ)^H))*traceCenter B N*Mlog N^202 := by
  have ht := (ratio_and_mass hr hm f.toSelected).2
  have he : traceScale N L (log ((p:ℝ)^H))*traceCenter B N = ct p L H B := by
    unfold traceScale traceCenter ct
    rw [div_mul_div_comm,mul_comm ((N:ℝ)+1),mul_div_mul_right _ _ (by positivity)]
  rwa [he]

theorem short_rows (hr : (p,s,N,k) ∈ remaining) (hw : HasRows p s N k) :
    ∃ A B L E H u δ b, ShortRows p s N k A B L E H u δ b := by
  obtain ⟨A,B,L,E,H,u,v,ht,f⟩ := hw
  obtain ⟨W,δ,b,h⟩ := f.shorter hr ht
  exact ⟨A,W,L,E,H,u,δ,b,h⟩

#print axioms short_rows
#print axioms ShortRows.lower
end Trinomial.FiniteApplication
