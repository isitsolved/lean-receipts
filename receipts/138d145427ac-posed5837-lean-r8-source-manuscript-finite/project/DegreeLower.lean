import TransformedGap
import TransformedIntegral
import NewtonGap
import RadialGap
import WindowGrowth

/-! §4. A weaker but sufficient replacement for the Mahler lower bound.
The first different elementary symmetric function forces a trace defect of
at least j. On a thin enough annulus every such defect is smaller than j. -/
noncomputable section
open Polynomial Real
open scoped ComplexConjugate
namespace Trinomial.FiniteApplication
variable {p N k E L H : ℕ} {s : ℤ} {A : ℤ[X]}

lemma y_conj_trace (A : ℤ[X]) (Q E j : ℕ) :
    conj (inverseTrace (yRoots A Q E) j) = inverseTrace (yRoots A Q E) j := by
  have he : (cpoly A).map (conj : ℂ →+* ℂ) = cpoly A := by
    rw [cpoly,Polynomial.map_map,RingHom.ext_int ((conj : ℂ →+* ℂ).comp _) (Int.castRingHom ℂ)]
  have h := (IsAlgClosed.splits (cpoly A)).roots_map (conj : ℂ →+* ℂ)
  rw [he] at h
  unfold inverseTrace yRoots
  conv => rhs; rw [h]
  simp only [map_multiset_sum,Multiset.map_map,Function.comp_def,map_mul,map_pow,
    map_inv₀,map_natCast]

theorem lower_via_traces (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N=L*E) (hk : k=L*H)
    (hm : 2 ≤ log (2*(N:ℝ))) :
    (L:ℝ) < 100*A.natDegree*log (2*(N:ℝ)) := by
  let Z := yRoots A (p^H) E
  have hcard : Z.card = A.natDegree := by
    rw [show Z = yRoots A (p^H) E from rfl,yRoots,Multiset.card_map,roots_size A ha.monic]
  have hne : Z ≠ Z.map Inv.inv := by
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (cpoly A).roots.card by rw [roots_size A ha.monic];exact ha.pos)
    have hx' : auxY (p^H) E x ∈ Z := Multiset.mem_map.mpr ⟨x,hx,rfl⟩
    intro he
    rw [he] at hx'
    obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp hx'
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact auxY_no_pair hr ha hN hk hx hz hxy.symm
  obtain ⟨hi,hi'⟩ := yRoots_integral hr ha hu hN hk
  obtain ⟨j,hj,hjm,hg⟩ := NewtonGap.trace_gap Z (Z.map Inv.inv)
    (Multiset.card_map _ _).symm hne hi hi'
  rw [Multiset.map_map] at hg
  by_contra! hh
  rw [← hcard] at hh
  apply hg.not_gt
  apply radial_gap (X:=Z) hj hjm (by linarith : 1 ≤ log (2*(N:ℝ))) hh
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact (auxY_formula hr ha hN hk hz).1
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact auxY_log hr ha hN hk hz hm
  · exact y_conj_trace _ _ _ _

theorem growth_from_seven (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N=L*E) (hk : k=L*H) :
    let M := log (2*(N:ℝ))
    100000000 ≤ M → (E:ℝ) ≤ (L:ℝ)^2*M^4 →
      M^10 ≤ E ∧ M^200 ≤ L ∧ A.natDegree ≤ (E:ℝ)^2*M^4 := by
  intro M hm h7
  apply WindowGrowth.growth hr ha hu hN hk hm _ h7
  have h5 := lower_via_traces hr ha hu hN hk (by change 2 ≤ M;linarith)
  refine h5.le.trans ?_
  change 100 * (A.natDegree:ℝ) * M ≤ A.natDegree*M^2
  rw [mul_comm 100,mul_assoc,sq]
  gcongr; linarith

#print axioms lower_via_traces
#print axioms growth_from_seven
end Trinomial.FiniteApplication
