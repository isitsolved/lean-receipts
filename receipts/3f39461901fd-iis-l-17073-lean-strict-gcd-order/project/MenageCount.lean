import MenageTrace
import MenageRook
import MenageMatrix

open Polynomial
open scoped Polynomial
namespace Menage

theorem productCount_facet {d m : ℕ} (hm : 2 ≤ m) :
    (productCount d m : ℤ) = facet (((Polynomial.Chebyshev.C ℤ (m:ℤ)).comp (X-2))^d) := by
  classical
  have hcard :
      productCount d m = Fintype.card
        {σ : Equiv.Perm (Fin m × Fin d) // ∀ i, (i,σ i) ∉ board (stepPerm d m)} := by
    apply Fintype.card_congr <| Equiv.subtypeEquivRight ?_
    intro σ
    simp only [ProductAvoids, board, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    rfl
  rw [hcard, avoid_count_eq_facet, rook_product_trace hm]
  change _ = facet _
  rw [show Matrix.of transition = transMatrix from rfl, trace_cyc (by omega)]

theorem T_gcd {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    T n k = productCount (n.gcd k) (n/(n.gcd k)) := by
  let d := n.gcd k
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k (by omega)
  have hnk : n/d*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  have hkk : d*(k/d)=k := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right n k)]
  have hdk : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have hm : 2 ≤ n/d := by
    by_contra! h
    have hle := Nat.mul_le_mul_right d (show n/d ≤ 1 by omega)
    simp only [one_mul,hnk] at hle
    omega
  simpa only [hnk,hkk] using T_eq_productCount (d:=d) (t:=k/d) hm (Nat.coprime_div_gcd_div_gcd hd)

theorem U_facet {m : ℕ} (hm : 2 ≤ m) :
    (U m : ℤ) = facet ((Polynomial.Chebyshev.C ℤ (m:ℤ)).comp (X-2)) := by
  have h := T_eq_productCount (d:=1) (t:=1) hm (Nat.coprime_one_right m)
  have h' := productCount_facet (d:=1) hm
  simpa [U, ←h] using h'

end Menage
