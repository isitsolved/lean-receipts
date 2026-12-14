import LocalBlock8Wild
import RowComplement8

/-! Transfer from the first Newton polygon to actual factors. P is
an output of the local argument. The last step no longer requires
coprimality of eP and hP. -/
noncomputable section
open Polynomial Real Trinomial.RowDerivative Trinomial.LocalBlock8
namespace Trinomial.FiniteApplication
variable {p N k d e h u v P L a b : ℕ} {s : ℤ} {A B : ℤ[X]}

structure InitialPair (p : ℕ) (s : ℤ) (N k : ℕ) (A B : ℤ[X]) (d e h u v : ℕ) : Prop where
  left : Side p s N k A
  unit : (A.eval 1).natAbs = 1
  right : Side p s N k B
  product : triZ p s N k = A*B
  splitN : N = d*e
  splitk : k = d*h
  count : d = u+v
  reduced : e.Coprime h
  slope : h < e
  positive : 0 < h
  first : 0 < u
  second : 0 < v
  degA : A.natDegree = e*u
  degB : B.natDegree = e*v+1
  constA : (A.coeff 0).natAbs = p^(h*u)
  constB : (B.coeff 0).natAbs = p^(h*v)
  eqn : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))

theorem initial_pair (hr : (p,s,N,k) ∈ remaining) :
    ∃ A B u v, InitialPair p s N k A B (N.gcd k) (N/N.gcd k) (k/N.gcd k) u v := by
  obtain ⟨A,ha,hu⟩ := unit_at_one hr
  let d := N.gcd k
  let e := N/d
  let h := k/d
  have hn : 0 < N := hr.2.2.1
  have hk : 0 < k := hr.2.2.2.1
  have hdp : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hN : N = d*e := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N k)).symm
  have hK : k = d*h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N k)).symm
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)) hdp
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

  have hlt : h < e := (Nat.mul_lt_mul_left hdp).mp (by rw [← hK,← hN];exact (box hr).1)
  exact ⟨A,B,u,v,ha,hu,hB,hb,hN,hK,hd,hc,hlt,hh,hup,hv,hda,hdb,
    by rw [pow_mul];exact h0,hb0,hprod⟩

lemma InitialPair.lift (f : InitialPair p s N k A B d e h u v) (hP : 0 < P)
    (hd : d=L*P) (hu : u=a*P) (hv : v=b*P)
    (ra : ∀ i, (p:ℤ)^((h*P)*(a-i/(e*P))) ∣ A.coeff i)
    (rb : ∀ i, (p:ℤ)^((h*P)*(b-i/(e*P))) ∣ B.coeff i) :
    RowPair p s N k A B L (e*P) (h*P) a b := by
  have he : 1 < e*P := (lt_of_le_of_lt f.positive f.slope).trans_le
    (Nat.le_mul_of_pos_right _ hP)
  have hda : A.natDegree = e*P*a := by rw [f.degA,hu];ring
  have hdb : B.natDegree = e*P*b+1 := by rw [f.degB,hv];ring
  refine ⟨f.left,f.unit,f.right,f.product,by rw [f.splitN,hd];ring,by rw [f.splitk,hd];ring,
    ?_,he,Nat.mul_pos f.positive hP,?_,?_,hda,hdb,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply Nat.mul_right_cancel hP
    rw [← hd,add_mul,← hu,← hv,f.count]
  · exact Nat.pos_of_mul_pos_right (f.first.trans_eq hu)
  · exact Nat.pos_of_mul_pos_right (f.second.trans_eq hv)
  · rw [f.constA,hu,← pow_mul,mul_right_comm h P a,mul_assoc]
  · rw [hda,Nat.mul_succ];omega
  · intro i; rw [Nat.cast_pow,← pow_mul];exact ra i
  · rw [hdb,Nat.mul_succ];omega
  · intro i; rw [Nat.cast_pow,← pow_mul];exact rb i

def HasRows (p : ℕ) (s : ℤ) (N k : ℕ) : Prop :=
  ∃ (A B : ℤ[X]) (L E H a b : ℕ), ¬ p ∣ L ∧ RowPair p s N k A B L E H a b

theorem numerator_rows (hr : (p,s,N,k) ∈ remaining) (hp : ¬ p ∣ k/N.gcd k) :
    HasRows p s N k := by
  obtain ⟨A,B,u,v,f⟩ := initial_pair hr
  obtain ⟨P,L,a,b,hP,hd,hu,hv,hl,ra,rb⟩ := wild_divisibility hr.1 hr.2.1 f.slope
    f.positive f.reduced hp f.count f.first f.second f.left.monic f.right.monic
    f.degA f.degB f.constA f.constB f.eqn
  exact ⟨A,B,L,_,_,a,b,hl,f.lift hP hd hu hv ra rb⟩

theorem first_rows (hr : (p,s,N,k) ∈ remaining) (hp : ¬ p ∣ N.gcd k ∨ ¬ p ∣ k/N.gcd k) :
    HasRows p s N k := by
  rcases hp with h|h
  · obtain ⟨A,B,u,v,f⟩ := tame_pair hr h
    exact ⟨A,B,_,_,_,u,v,h,f⟩
  · exact numerator_rows hr h

theorem RowPair.height (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B d e h u v) (hn : ¬N ∣ 2*k) : p^h ≤ 2*N := by
  have h1 := trace_nonzero hr f.left f.unit hn
  rw [sint_eq f.left.monic] at h1
  have h2 : sint A 1 ≠ 0 := by exact_mod_cast h1
  have h3 : p^h ∣ (sint A 1).natAbs := Int.natCast_dvd.mp
    (by rw [Nat.cast_pow];exact (f.congruences hr).1)
  have hm : ‖powerTrace (cpoly A).roots 1‖ ≤ N*(2:ℝ) := by
    apply moment_bound f.left _ (by norm_num)
    intro z hz;simpa using (open_annulus hr (side_eq f.left hz)).2.le
  rw [sint_eq f.left.monic,Complex.norm_intCast] at hm
  have hm' : |sint A 1| ≤ (N:ℤ)*2 := by exact_mod_cast hm
  rw [← Int.natCast_natAbs] at hm'
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h2) h3).trans (by omega)

#print axioms initial_pair
#print axioms first_rows
#print axioms RowPair.height
end Trinomial.FiniteApplication
