import LocalBlock8Full
import RowShort8

/-! §§3–6 without exclusions on p. Existence, both sets of congruences,
the height test and the lower bound are unconditional in the range used
in the proof. The elementary proof does not require formulas (3)–(4). -/
noncomputable section
open Polynomial Real Trinomial.LocalBlock8
namespace Trinomial.FiniteApplication
variable {p N k m : ℕ} {s : ℤ}

theorem full_pair (hr : (p,s,N,k) ∈ remaining) (hs : 2*k ≤ N) :
    ∃ A B L E H a b P, ¬ p ∣ L ∧ RowPair p s N k A B L E H a b ∧
    0 < P ∧ N.gcd k = L*P ∧ E = (N/N.gcd k)*P ∧ H = (k/N.gcd k)*P := by
  obtain ⟨A,B,u,v,f⟩ := initial_pair hr
  have hn : 0 < N := hr.2.2.1
  have hd := Nat.gcd_pos_of_pos_left k hn
  have he : 2*(k/N.gcd k) ≤ N/N.gcd k := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm,← f.splitk,← f.splitN]
    exact hs
  obtain ⟨P,L,a,b,hP,hL,hu,hv,hl,ra,rb⟩ := full_divisibility hr.1 hr.2.1 he
    f.positive f.reduced f.count f.first f.second f.left.monic f.right.monic
    f.degA f.degB f.constA f.constB f.eqn
  exact ⟨A,B,L,_,_,a,b,P,hl,f.lift hP hL hu hv ra rb,hP,hL,rfl,rfl⟩

theorem rows_exist (hr : (p,s,N,k) ∈ remaining) (hs : 2*k ≤ N) : HasRows p s N k := by
  obtain ⟨A,B,L,E,H,u,v,_,hl,f,_⟩ := full_pair hr hs
  exact ⟨A,B,L,E,H,u,v,hl,f⟩

theorem full_window (hr : (p,s,N,k) ∈ remaining) (hs : 2*k ≤ N) :
    ∃ A B L E H u δ b, ShortRows p s N k A B L E H u δ b :=
  short_rows hr (rows_exist hr hs)

theorem height_power (hr : (p,s,N,k) ∈ remaining) (hs : 2*k < N) :
    ∃ L H, ¬p ∣ L ∧ L ∣ N ∧ k = L*H ∧ 1 < L ∧ p^H ≤ 2*N := by
  obtain ⟨A,B,L,E,H,a,b,hl,f⟩ := rows_exist hr hs.le
  have hk : 0 < k := hr.2.2.2.1
  have hnd : ¬ N ∣ 2*k := fun h => hs.not_ge (Nat.le_of_dvd (by omega) h)
  exact ⟨L,H,hl,⟨E,f.splitN⟩,f.splitk,by have := f.count;have := f.first;have := f.second;omega,
    f.height hr hnd⟩

theorem height_reduced (hr : (p,s,N,k) ∈ remaining) (hs : 2*k < N) :
    p^(k/N.gcd k) ≤ 2*N := by
  obtain ⟨A,B,L,E,H,a,b,P,_,f,hP,_,_,hH⟩ := full_pair hr hs.le
  have hk : 0 < k := hr.2.2.2.1
  have hnd : ¬ N ∣ 2*k := fun h => hs.not_ge (Nat.le_of_dvd (by omega) h)
  refine le_trans ?_ (f.height hr hnd)
  exact Nat.pow_le_pow_right (show p.Prime from hr.1).pos
    (by rw [hH];exact Nat.le_mul_of_pos_right _ hP)

theorem height_original (hr : (p,m,k) ∈ counterexamples) (hs : 2*k < m) :
    p^(k/m.gcd k) ≤ 4*m := by
  have h := height_reduced ((mem_iff _ _ _).mp hr).2 (by omega)
  rw [Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at h
  omega

theorem irreducible_by_height (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k)
    (hs : 2*k < m) (h : 4*m < p^(k/m.gcd k)) :
    Irreducible (X*(X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra he
  exact h.not_ge (height_original ⟨hp,hp3,by omega,hk,he⟩ hs)

#print axioms full_pair
#print axioms full_window
#print axioms height_power
#print axioms irreducible_by_height
end Trinomial.FiniteApplication
