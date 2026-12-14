import LocalBlock8
import RowTrace8
import BlockFrontier

/-! An actual selection in the tame case. The large-height lower
bound in §6 is unconditional here. We keep the complementary factor
in the output for the higher Newton sums. -/
noncomputable section
open Polynomial Real Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p N k e d h u v : ℕ} {s : ℤ} {A B : ℤ[X]}

structure RowPair (p : ℕ) (s : ℤ) (N k : ℕ) (A B : ℤ[X]) (d e h u v : ℕ) : Prop where
  left : Side p s N k A
  unit : (A.eval 1).natAbs = 1
  right : Side p s N k B
  product : triZ p s N k = A*B
  splitN : N = d*e
  splitk : k = d*h
  count : d = u+v
  above : 1 < e
  positive : 0 < h
  first : 0 < u
  second : 0 < v
  degA : A.natDegree = e*u
  degB : B.natDegree = e*v+1
  constA : (A.coeff 0).natAbs = (p^h)^u
  regA : regular (p^h) e u A
  regB : regular (p^h) e v B

lemma RowPair.product_eq (f : RowPair p s N k A B d e h u v) :
    A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*((p^h:ℕ):ℤ)^(u+v)) := by
  rw [← f.product,triZ,f.splitN,f.splitk,mul_comm d e,mul_comm d h,
    f.count,pow_mul (p:ℤ),Nat.cast_pow]

lemma RowPair.Q_gt (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B d e h u v) :
    1 < p^h := one_lt_pow₀ (show p.Prime from hr.1).one_lt f.positive.ne'

theorem tame_pair_of_side (hr : (p,s,N,k) ∈ remaining) (ht : ¬p ∣ N.gcd k)
    (ha : Side p s N k A) (hu : (A.eval 1).natAbs = 1) :
    ∃ B u v, RowPair p s N k A B (N.gcd k) (N/N.gcd k) (k/N.gcd k) u v := by
  let d := N.gcd k
  let e := N/d
  let h := k/d
  have hn : 0 < N := hr.2.2.1
  have hk : 0 < k := hr.2.2.2.1
  have hdp : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hN : N = d*e := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N k)).symm
  have hK : k = d*h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N k)).symm
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)) hdp
  have he : 1 < e := lt_of_le_of_lt hh ((Nat.mul_lt_mul_left hdp).mp
      (by rw [← hK,← hN];exact (box hr).1) : h < e)
  have hc : e.Coprime h := Nat.coprime_div_gcd_div_gcd hdp
  obtain ⟨u,hup,hud,hda,h0⟩ := block_count hr ha hu
  change A.natDegree = e*u at hda
  change (A.eval 0).natAbs = (p^h)^u at h0
  let v := d-u
  have hd : d = u+v := (Nat.add_sub_of_le hud.le).symm
  have hv : 0 < v := Nat.sub_pos_of_lt hud
  obtain ⟨B,hb⟩ := ha.dvd
  obtain ⟨hm,hdab⟩ := triZ_data p s N k
  rw [hb] at hm hdab
  have hbm := ha.monic.of_mul_monic_left hm
  rw [natDegree_mul ha.monic.ne_zero hbm.ne_zero] at hdab
  have hdb : B.natDegree = e*v+1 := by
    have hw : N = e*u+e*v := hN.trans (by rw [mul_comm,hd,mul_add])
    omega
  have hpos := ha.pos
  have hB : Side p s N k B := ⟨hbm,by omega,by omega,⟨A,hb.trans (mul_comm _ _)⟩⟩
  have hp : p.Prime := hr.1
  have hb0 : (B.coeff 0).natAbs = p^(h*v) := by
    have ht0 := constant_eval (p:=p) (k:=k) hn hr.2.1
    rw [hb,eval_mul,Int.natAbs_mul,h0,hK,mul_comm d h,hd,mul_add,pow_add,pow_mul p h u] at ht0
    rw [coeff_zero_eq_eval_zero]
    exact Nat.mul_left_cancel (pow_pos (pow_pos hp.pos h) u) ht0
  rw [← coeff_zero_eq_eval_zero] at h0
  have hprod : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d)) := by
    rw [← hb,triZ,hN,hK,mul_comm d e,mul_comm d h]
  obtain ⟨ra,rb⟩ := LocalBlock8.divisibility hp hr.2.1 he hh hc ht hd hup hv ha.monic hbm
    hda hdb (by rw [pow_mul];exact h0) hb0 hprod
  refine ⟨B,u,v,ha,hu,hB,hb,hN,hK,hd,he,hh,hup,hv,hda,hdb,h0,
    ⟨by change A.natDegree < e*(u+1); rw [hda,Nat.mul_succ];omega,?_⟩,
    ⟨by change B.natDegree < e*(v+1);rw [hdb,Nat.mul_succ];omega,?_⟩⟩
  · intro i;rw [Nat.cast_pow,← pow_mul];exact ra i
  · intro i;rw [Nat.cast_pow,← pow_mul];exact rb i

theorem tame_pair (hr : (p,s,N,k) ∈ remaining) (ht : ¬p ∣ N.gcd k) :
    ∃ A B u v, RowPair p s N k A B (N.gcd k) (N/N.gcd k) (k/N.gcd k) u v := by
  obtain ⟨A,ha,hu⟩ := unit_at_one hr
  exact ⟨A,tame_pair_of_side hr ht ha hu⟩

theorem RowPair.congruences (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B d e h u v) :
    (p:ℤ)^h ∣ sint A 1 ∧ (p:ℤ)^h ∣ (d:ℤ)*dint A 1-u := by
  have h1 := first_congruences hr f.left (f.Q_gt hr) f.above f.first f.regA f.regB
    f.degA f.constA f.product_eq
  rw [Nat.cast_pow] at h1
  rw [f.count]
  exact h1

theorem RowPair.bound (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B d e h u v) (hm : 100000000 ≤ Mlog N) :
    (d:ℝ) < e*Mlog N^40 ∧ 1 < mass N p d h A.natDegree :=
  mass_lower hr hm f.left f.unit f.splitN f.splitk f.first
    (by rw [f.count];exact Nat.lt_add_of_pos_right f.second)
    (f.degA.trans (mul_comm _ _)) (f.congruences hr).2

theorem tame_growth (hr : (p,s,N,k) ∈ remaining) (ht : ¬p ∣ N.gcd k)
    (hm : 100000000 ≤ Mlog N) :
    (N:ℝ) < ((N / N.gcd k:ℕ):ℝ)^2*Mlog N^40 := by
  obtain ⟨A,B,u,v,f⟩ := tame_pair hr ht
  have hn : (N:ℝ) = (N.gcd k:ℝ)*((N/N.gcd k:ℕ):ℝ) := by exact_mod_cast f.splitN
  have he : (0:ℝ) < ((N/N.gcd k:ℕ):ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt f.above)
  calc
    (N:ℝ) = _ := hn
    _ < _ := mul_lt_mul_of_pos_right (f.bound hr hm).1 he
    _ = _ := by ring

#print axioms tame_pair
#print axioms RowPair.bound
#print axioms tame_growth
end Trinomial.FiniteApplication
