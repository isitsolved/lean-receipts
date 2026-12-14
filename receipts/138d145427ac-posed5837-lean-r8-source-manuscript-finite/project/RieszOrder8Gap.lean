import RieszOrder8Induction

/-! The residue-sensitive lifting theorem applied to a trinomial.
There is no coprimality hypothesis on e and h here. The relevant
input is coprimality of the two initial forms, plus support in e*r. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p e h r u v d : ℕ} {s : ℤ} {A B F : ℤ[X]}

lemma trinomial_reslayer [hp : Fact p.Prime] (hs : s=1 ∨ s= -1)
    (he : 0 < e) (hd : 0 < d) (hrd : r ∣ d)
    (hf : F = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    ∀ k, badLayer e h r k (form p e h (e*(h*d)+k) F) = 0 := by
  have hn := Nat.mul_pos he hd
  have hv : padicValInt p (-(s*(p:ℤ)^(h*d))) = h*d := by
    change padicValNat p (-(s*(p:ℤ)^(h*d))).natAbs = h*d
    rcases hs with rfl | rfl <;> simp
  have coeff_F (i : ℕ) : F.coeff i =
      (if i = e*d+1 then 1 else 0) - (if i = e*d then 1 else 0) -
        (if i=0 then s*(p:ℤ)^(h*d) else 0) := by
    rw [hf,coeff_sub,coeff_sub,coeff_C,coeff_X_pow,coeff_X_pow]
  have hdiv : e*r ∣ e*d := Nat.mul_dvd_mul_left e hrd
  intro k
  apply badLayer_zero_iff.mpr
  intro i hi
  rw [coeff_form]
  by_contra hne
  obtain ⟨hcoeff,hw⟩ := part_ne_iff.mp hne
  apply hi
  by_cases h0 : i=0
  · subst i
    have hc : F.coeff 0 = -(s*(p:ℤ)^(h*d)) := by simp [coeff_F,Ne.symm hn.ne']
    simp only [wt,hc,hv,mul_zero,zero_add] at hw
    have hk : k=0 := by omega
    rw [hk]
    exact resgood_zero (dvd_zero _)
  by_cases h1 : i=e*d
  · subst i
    have hc : F.coeff (e*d) = -1 := by simp [coeff_F,hn.ne']
    have ha : padicValInt p (-1) = 0 := by change padicValNat p (-1:ℤ).natAbs = 0; simp
    rw [wt,hc,ha] at hw
    have hk : k=0 := by nlinarith only [hw]
    rw [hk]
    exact resgood_zero hdiv
  by_cases h2 : i=e*d+1
  · subst i
    have hc : F.coeff (e*d+1) = 1 := by simp [coeff_F]
    rw [wt,hc,padicValInt.one] at hw
    refine ⟨1,0,by nlinarith only [hw],?_⟩
    simpa using (Nat.modEq_zero_iff_dvd.mpr hdiv).add_right 1
  exact (hcoeff (by simp [coeff_F,h0,h1,h2])).elim

theorem residue_divisibility (hp : p.Prime) (hs : s=1 ∨ s= -1)
    (he : 0 < e) (hh : 0 < h) (_hr : 0 < r)
    (hru : r ∣ u) (hrv : r ∣ v) (hd : d=u+v) (hdpos : 0 < d)
    (hA : A.Monic) (hda : A.natDegree=e*u)
    (hA0 : (A.coeff 0).natAbs=p^(h*u)) (hB0 : (B.coeff 0).natAbs=p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d)))
    (hc : IsCoprime (form p e h (e*(h*u)) A) (form p e h (e*(h*v)) B))
    (hSA : ∀ i, (form p e h (e*(h*u)) A).coeff i ≠ 0 → e*r ∣ i)
    (hSB : ∀ i, (form p e h (e*(h*v)) B).coeff i ≠ 0 → e*r ∣ i) :
    (∀ i, (p:ℤ)^(h*r*(u/r-i/(e*r))) ∣ A.coeff i) ∧
    (∀ i, (p:ℤ)^(h*r*(v/r-i/(e*r))) ∣ B.coeff i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hrd : r ∣ d := hd.symm ▸ dvd_add hru hrv
  have hl := (trinomial hs he hh hdpos hab).1
  have hg := trinomial_reslayer hs he hdpos hrd hab
  have hw : e*(h*d) = e*(h*u)+e*(h*v) := by rw [hd]; ring
  rw [hw] at hl hg
  obtain ⟨ha,ha'⟩ := weight_constant e hA0
  obtain ⟨hb,hb'⟩ := weight_constant e hB0
  obtain ⟨hx,hy⟩ := min_unique he ha'.symm hb'.symm ha hb hl
  have htop : (form p e h (e*(h*u)) A).coeff A.natDegree ≠ 0 := by
    rw [coeff_form,hA.coeff_natDegree,hda]
    exact part_ne_iff.mpr ⟨one_ne_zero,by rw [wt,padicValInt.one]; ring⟩
  have hgap := no_resgap he hx hy hc htop hSA hSB hg
  exact ⟨divisibility_of_no_resgap he hru hx (fun k => (hgap k).1),
    divisibility_of_no_resgap he hrv hy (fun k => (hgap k).2)⟩

#print axioms residue_divisibility
end Trinomial.LocalBlock8
