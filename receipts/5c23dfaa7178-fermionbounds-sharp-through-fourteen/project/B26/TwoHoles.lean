import B26.Blocked
import B26.Dual

/-! Yang's bound for a two-form times an arbitrary exterior form
in even dimension. By particle–hole duality this gives every cut
of every state with precisely two unoccupied orbitals. -/
namespace B26

lemma yang_cycle (a b c : ℕ) : yang a b c = yang b c a := by
  unfold yang
  rw [Nat.add_comm b a,Nat.add_comm c a,show b+c+a = a+b+c by omega]
  ring

namespace Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma pair_even {k c : ℕ} (hd : Fintype.card ι = 2*(k+1+c)) :
    Bound ι 2 (2*k) (yang 1 k c) := by
  have h := yang_two (n:=k+1) hd (by omega) (by omega)
  rw [← yang_catalogue (by omega : k+1 ≤ k+1+c) (by omega),show 2/2 = 1 by decide,
    show (2*(k+1)-2)/2=k by omega,show k+1+c-(k+1) = c by omega,
    show 2*(k+1) = 2+2*k by omega] at h
  exact (density_iff (yang_pos ..).le).mp h

lemma pair_odd_max {k c : ℕ} (hd : Fintype.card ι = 2*(k+1+c+1))
    {x y : State ι} (hx : Degree 2 x) (hy : Degree (2*k+1) y) (sx : sq x = 1) (sy : sq y = 1)
    (hm : Bound ι 2 (2*k+1) (sq (wedge x y))) (hp : pairedOn x univ) :
    sq (wedge x y) ≤ yang 1 k c := by
  obtain ⟨t,ht⟩ : ∃ t, y t ≠ 0 := by
    by_contra! h
    have h0 : y = 0 := funext h
    have hz := (sq_zero_iff y).mpr h0
    linarith
  have hcard : t.card = 2*k+1 := by_contra fun h => ht (hy _ h)
  obtain ⟨i,hi,j,_,hj,a,b⟩ := hp t (subset_univ _) (by omega)
  have hij : i ≠ j := by rintro rfl; contradiction
  have hpos : 0 < sq (mask i j y) := (sq_nn _).lt_of_ne (by
    intro h
    have hz := congrFun ((sq_zero_iff _).mp h.symm) t
    simp [mask,hi,hj,ht] at hz)
  have he := best_right hx hy sx sy hm (mask_deg hy i j)
  rw [wedge_mask hx a b,mask_ip,mask_ip,mask_sq hij,remove_pair hx a] at he
  let s := ({i,j}:Finset ι)ᶜ
  have hd' : Fintype.card ↥s = 2*(k+1+c) := by
    rw [Fintype.card_coe,card_compl,card_pair hij,hd]; omega
  have h := pair_even hd' _ _ (shrink_deg hx s) (shrink_deg (ann_deg hy i) s)
  apply le_of_mul_le_mul_right _ hpos
  rw [← he,mask_sq hij y]
  exact h.trans (mul_le_mul_of_nonneg_right (by
    simpa only [sx,mul_one] using mul_le_mul_of_nonneg_left (shrink_le s x) (yang_pos 1 k c).le)
    (sq_nn _))

theorem pair_odd {k c : ℕ} (hd : Fintype.card ι = 2*(k+1+c+1)) :
    Bound ι 2 (2*k+1) (yang 1 k c) := by
  apply reduce_max (yang_pos ..).le
  intro x y hx hy sx sy _ hm
  have hs : separated x univ := by intro l hl; simp at hl
  obtain ⟨u,v,hu,hv,su,sv,e,_,hp⟩ :=
    pair_coordinates hx hy sx sy hs (by rw [card_univ,hd])
  rw [← e] at hm ⊢
  exact pair_odd_max hd hu hv su sv hm hp

/-- Either parity of the second degree. The third degree is the
number of unoccupied orbitals in the exterior product. -/
theorem pair_any {p q : ℕ} (hd : Fintype.card ι = 2+p+q)
    (he : p%2 = q%2) : Bound ι 2 p (yang 1 (p/2) (q/2)) := by
  by_cases h : p%2 = 0
  · have e := pair_even (k:=p/2) (c:=q/2) (ι:=ι) (by omega)
    rwa [show 2*(p/2) = p by omega] at e
  · have e := pair_odd (k:=p/2) (c:=q/2) (ι:=ι) (by omega)
    rwa [show 2*(p/2)+1 = p by omega] at e

theorem two_holes {m n K : ℕ} (hm : Fintype.card ι = 2*m) (hn : m = n+1) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  rw [← yang_catalogue (by omega : n ≤ m) hk,show m-n = 1 by omega,
    ← yang_cycle 1]
  conv => arg 2; rw [show 2*n = K+(2*n-K) by omega]
  apply (density_iff (p:=K) (q:=2*n-K) (yang_pos ..).le).mpr
  exact ((pair_any (ι:=ι) (p:=K) (q:=2*n-K) (by omega) (by omega)).swap.cycle
    (p:=2*n-K) (by omega) (yang_pos ..).le).swap

end
end Fock
end B26
