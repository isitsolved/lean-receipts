import SignedEnergy
import SignedScalar
import PrimePowerRadius

noncomputable section
open Polynomial
namespace Trinomial
open Cubic BinEnergy

lemma signed_less {d e q j : ℕ} {A B : ℤ[X]} (hd : 0 < d) (heven : Even d)
    (ha : A.Monic) (hb : B.Monic) (hf : poly d e q = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hq : 0 < q) (hbudget : Nat.choose (2*e) e < q*(q-1)+2^e)
    (hj : 0 < j) (hj' : j ≤ d*e+1) :
    ((Cubic.flip A B).coeff j).natAbs < q := by
  obtain ⟨s,hs,hE⟩ := signed_energy hd heven ha hb hf hu j hj hj'
  have ht : (-1:ℤ)^(j+1) = 1 ∨ (-1:ℤ)^(j+1) = -1 := by
    rcases Nat.even_or_odd (j+1) with ho|ho
    · exact Or.inl ho.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  have hbud : (Nat.choose (2*e) e:ℤ) < (q:ℤ)*((q:ℤ)-1)+2^e := by
    have h := Int.ofNat_lt.mpr hbudget
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  let z := (Cubic.flip A B).coeff j
  have hpos : (1:ℤ) ≤ q := by omega
  have hh : z^2-z < (q:ℤ)*((q:ℤ)-1) ∨ z^2+z < (q:ℤ)*((q:ℤ)-1) := by
    unfold z
    rcases hs with u|u <;> rcases ht with v|v <;> rw [u,v] at hE <;>
      first | left; linarith | right; linarith
  have aux (x : ℤ) (hx : (q:ℤ) ≤ x) : (q:ℤ)*((q:ℤ)-1) ≤ x^2-x ∧
      (q:ℤ)*((q:ℤ)-1) ≤ x^2+x := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ x+(q:ℤ)-1 by omega)]
  change z.natAbs < q
  by_contra! h
  rcases (show (q:ℤ) ≤ z ∨ (q:ℤ) ≤ -z by omega) with u|u
  · obtain ⟨a,b⟩ := aux _ u
    rcases hh with hh|hh <;> linarith
  · obtain ⟨a,b⟩ := aux _ u
    rcases hh with hh|hh <;> linarith

lemma signed_self {d e q j : ℕ} (hd : 0 < d) (heven : Even d)
    (hm : (poly d e q).Monic) (hq : 0 < q) (hbudget : Nat.choose (2*e) e < q*(q-1)+2^e)
    (hj : 0 < j) (hj' : j ≤ d*e+1) : ((poly d e q).coeff j).natAbs < q := by
  have ee := signed_less hd heven (monic_one (R:=ℤ)) hm (one_mul _).symm
    (Or.inl (by simp)) hq hbudget hj hj'
  have hrev : (1:ℤ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1:ℤ)
  simpa [Cubic.flip,hrev] using ee

lemma first_flip_eq {d e q j : ℕ} {A B : ℤ[X]} (hf : poly d e q = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hl : ∀ i < j, (diff A).coeff i = 0) :
    (Cubic.flip A B).coeff j = (poly d e q).coeff j - (q:ℤ)*(diff A).coeff j := by
  have cp : A.coeff 0 * B.coeff 0 = -(q:ℤ) := by
    rw [← coeff_mul_zero,← hf,BinEnergy.coeff_zero]
  have ss : C (A.coeff 0)*C (A.coeff 0) = (1 : ℤ[X]) := by
    rcases hu with h|h <;> simp [h]
  have hsub : Cubic.flip A B - poly d e q = C (A.coeff 0) * (diff A * B) := by
    rw [hf,Cubic.flip,diff]
    linear_combination A*B*ss
  have e' := congrArg (fun P : ℤ[X] => P.coeff j) hsub
  simp only [coeff_sub,coeff_C_mul,leading_conv B hl] at e'
  linear_combination e' + (diff A).coeff j * cp

lemma first_signed {d e p h : ℕ} (hd : 0 < d) (heven : Even d)
    (hp : Nat.Prime p) (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h)
    (hbudget : Nat.choose (2*e) e < p^h*(p^h-1)+2^e)
    {A B : ℤ[X]} (ha : A.Monic) (hb : B.Monic) (hf : poly d e (p^h) = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hne : diff A ≠ 0) :
    ∃ (j : ℕ) (c f : ℤ), 0 < j ∧ j ≤ d*e+1 ∧ (c = 1 ∨ c = -1) ∧
      (f = 0 ∨ (f = 1 ∧ (-1:ℤ)^(j+1) = 1)) ∧
      (Cubic.flip A B).coeff j = f - ((p^h:ℕ):ℤ)*c := by
  obtain ⟨j,hj,hj',hl,hc',_⟩ := reduced_bound hd ha hb hf hu hne
  have hmax := bound d e (p^h) j hd hj
  have pos : 0 < p^h := pow_pos hp.pos _
  have hm : (poly d e (p^h)).Monic := hf.symm ▸ ha.mul hb
  have hbl := signed_less hd heven ha hb hf hu pos hbudget hj hj'
  rw [first_flip_eq hf hu hl] at hbl
  have hfl := signed_self hd heven hm pos hbudget hj hj'
  have hedge := signed_self hd heven hm pos hbudget (j:=d+1) (by omega)
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)
  have ec := coeff_step d e (p^h) 1 hd
  rw [mul_one,Nat.choose_one_right] at ec
  rw [ec] at hedge
  have hqe : e < p^h := by omega
  have hc1 : ((diff A).coeff j).natAbs = 1 := by
    by_contra! hu'
    have ht := Nat.mul_le_mul_left (p^h) (show 2 ≤ ((diff A).coeff j).natAbs by omega)
    have heq := Int.natAbs_mul ((p^h:ℕ):ℤ) ((diff A).coeff j)
    rw [Int.natAbs_natCast] at heq
    omega
  have hnc : ¬(p:ℤ) ∣ (diff A).coeff j := by
    intro hv
    have hp1 : (p:ℤ) ∣ 1 := by
      rcases (show (diff A).coeff j = 1 ∨ (diff A).coeff j = -1 by omega) with eq|eq
      · rwa [eq] at hv
      · simpa [eq] using hv
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
  have hlow := first_small hd hp hh he hc hqe ha hf hu hj hl hnc
  refine ⟨j,(diff A).coeff j,(poly d e (p^h)).coeff j,hj,hj',by omega,?_,
    first_flip_eq hf hu hl⟩
  by_cases hz : (poly d e (p^h)).coeff j = 0
  · exact Or.inl hz
  refine Or.inr ⟨by omega,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hdk : d ∣ k := by
    by_contra hd'
    rw [coeff_succ _ _ _ _ hd,if_neg hd'] at hz
    exact hz rfl
  have hke : Even k := heven.trans_dvd hdk
  have hke' : Even (k+1+1) := by rw [Nat.even_iff] at hke ⊢; omega
  exact hke'.neg_one_pow

#print axioms first_signed
end Trinomial
