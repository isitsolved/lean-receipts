import OriginalFilter8
import Mathlib.Algebra.CharP.Two

/-! Small exponents in the odd-prime family. The effective filter
forces gcd(m,k)=2 up to m=11. At m=10 the monic side of the
associated trinomial must have degree 5, 10 or 15. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

theorem map_binary {p m k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (triZ p 1 m k).map (Int.castRingHom (ZMod 2)) = X^(m+1)+X^m+1 := by
  have hp1 : (p:ZMod 2) = 1 := by
    obtain ⟨n,hn⟩ := hp.odd_of_ne_two (by omega)
    rw [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  simp only [triZ,one_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
    Int.coe_castRingHom,Int.cast_pow,Int.cast_natCast,hp1,one_pow,map_one,CharTwo.sub_eq_add]

theorem small_filter_gcd_two {p m k : ℕ} (hr : (p,m,k) ∈ counterexamples) (hm : m ≤ 11) :
    m.gcd k = 2 := by
  have hm0 : 0 < m := hr.2.2.1
  have hpos := Nat.gcd_pos_of_pos_left k hm0
  have hD := (original_filter hr).1
  have hle := Nat.le_of_dvd hpos (Nat.ordCompl_dvd (m.gcd k) p)
  have hmul := (Nat.le_div_iff_mul_le hpos).mp (small_constants hr).2.2
  omega

theorem nine_irreducible {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k) :
    Irreducible (X*(X^2+1)^9+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  have hr : (p,9,k) ∈ counterexamples := ⟨hp,hp3,by decide,hk,hred⟩
  have h := Nat.gcd_dvd_left 9 k
  rw [small_filter_gcd_two hr (by decide)] at h
  exact (by decide : ¬ 2 ∣ 9) h

theorem ten_binary {p k : ℕ} (hr : (p,10,k) ∈ counterexamples)
    (hf : ∀ A : (ZMod 2)[X], A ∣ (X^21+X^20+1) → 7 ∣ A.natDegree) : False := by
  have hg := small_filter_gcd_two hr (by decide)
  have ht := ((mem_iff _ _ _).mp hr).2
  obtain ⟨A,B,u,v,f⟩ := initial_pair ht
  have hd := f.count
  have hdeg := f.degA
  rw [Nat.gcd_mul_left,hg] at hd hdeg
  have ha : 7 ∣ A.natDegree := by
    rw [← f.left.monic.natDegree_map (Int.castRingHom (ZMod 2))]
    apply hf
    have he := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) f.product
    rw [map_binary hr.1 hr.2.1,Polynomial.map_mul] at he
    exact ⟨_,he⟩
  have hu := f.first
  have hv := f.second
  norm_num at hd hdeg
  omega

#print axioms map_binary
#print axioms small_filter_gcd_two
#print axioms nine_irreducible
#print axioms ten_binary
end Trinomial.FiniteApplication
