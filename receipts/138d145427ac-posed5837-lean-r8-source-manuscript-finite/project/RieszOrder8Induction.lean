import RieszOrder8Projection

/-! Strong induction on weight, with a residue test at each index.
Both factors are treated even if only A has its top coefficient on
the initial face. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Trinomial.LocalBlock8

variable {p e h r i j u v d w x y : ℕ} {a b : ℤ} {A B : ℤ[X]}

lemma badLayer_add {P Q : (ZMod p)[X]} :
    badLayer e h r w (P+Q) = badLayer e h r w P + badLayer e h r w Q := by
  ext n
  rw [coeff_badLayer,coeff_add,coeff_add,coeff_badLayer,coeff_badLayer]
  split <;> simp

lemma badLayer_degree (P : (ZMod p)[X]) :
    (badLayer e h r w P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_badLayer,coeff_eq_zero_of_natDegree_lt hi]
  simp

lemma badLayer_start {P : (ZMod p)[X]}
    (hs : ∀ i, P.coeff i ≠ 0 → e*r ∣ i) : badLayer e h r 0 P = 0 := by
  apply badLayer_zero_iff.mpr
  intro i hi
  by_contra hne
  exact hi (resgood_zero (hs i hne))

variable [hp : Fact p.Prime]

lemma reschecked_of_earlier (hx : Lower p e h x A)
    (hprev : ∀ k < w, badLayer e h r k (form p e h (x+k) A) = 0) :
    ∀ i, ResChecked p e h r x w i (A.coeff i) := by
  intro i hi
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hx i hi)
  refine ⟨k,hk,?_⟩
  intro hlt
  by_contra hn
  have hz := badLayer_zero_iff.mp (hprev k hlt) i hn
  rw [coeff_form] at hz
  exact part_ne_iff.mpr ⟨hi,hk⟩ hz

lemma badLayer_mul_right {P Q : (ZMod p)[X]}
    (hq : ∀ i, Q.coeff i ≠ 0 → e*r ∣ i) :
    badLayer e h r w (P*Q) = badLayer e h r w P*Q := by
  rw [mul_comm P Q,badLayer_mul hq,mul_comm]

lemma no_resgap (he : 0 < e) (hx : Lower p e h x A) (hy : Lower p e h y B)
    (hc : IsCoprime (form p e h x A) (form p e h y B))
    (htop : (form p e h x A).coeff A.natDegree ≠ 0)
    (hSA : ∀ i, (form p e h x A).coeff i ≠ 0 → e*r ∣ i)
    (hSB : ∀ i, (form p e h y B).coeff i ≠ 0 → e*r ∣ i)
    (hab : ∀ k, badLayer e h r k (form p e h (x+y+k) (A*B)) = 0) :
    ∀ k, badLayer e h r k (form p e h (x+k) A) = 0 ∧
      badLayer e h r k (form p e h (y+k) B) = 0 := by
  have hne : form p e h x A ≠ 0 := by
    intro hz
    exact htop (by rw [hz, coeff_zero])
  have hdeg : (form p e h x A).natDegree = A.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (form_natDegree_le _ _ _ _ _) htop
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨badLayer_start hSA,badLayer_start hSB⟩
    have hxa := reschecked_of_earlier (w:=k) (r:=r) hx (fun l hl => (ih l hl).1)
    have hyb := reschecked_of_earlier (w:=k) (r:=r) hy (fun l hl => (ih l hl).2)
    have hz := hab k
    rw [form_mul_resgap he hk hxa hyb,badLayer_add,badLayer_mul hSA,
      badLayer_mul_right hSB] at hz
    have hd : form p e h x A ∣ badLayer e h r k (form p e h (x+k) A) := by
      apply hc.dvd_of_dvd_mul_right
      exact ⟨-badLayer e h r k (form p e h (y+k) B),
        by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right hz⟩
    have haz : badLayer e h r k (form p e h (x+k) A) = 0 := by
      by_contra han
      have hle := natDegree_le_of_dvd hd han
      rw [hdeg] at hle
      have hdeq := Nat.le_antisymm
        ((badLayer_degree _).trans (form_natDegree_le p e h (x+k) A)) hle
      have htop' := mt (Polynomial.leadingCoeff_eq_zero.mp) han
      rw [leadingCoeff,hdeq,coeff_badLayer,coeff_form] at htop'
      rw [coeff_form] at htop
      have heq := (part_ne_iff.mp htop).2
      split at htop'
      · exact htop' rfl
      · have heq' := (part_ne_iff.mp htop').2
        exact hk (by omega)
    rw [haz,zero_mul,add_zero] at hz
    exact ⟨haz,(mul_eq_zero.mp hz).resolve_left hne⟩

lemma dvd_of_resgood (he : 0 < e) (hru : r ∣ u) {k : ℕ} (hg : ResGood e h r k i)
    (hw : wt p e h i a = e*(h*u)+k) :
    (p:ℤ)^(h*r*(u/r-i/(e*r))) ∣ a := by
  obtain ⟨m,n,rfl,hm⟩ := hg
  unfold wt at hw
  have hir : h*(i%(e*r)) ≤ h*m :=
    Nat.mul_le_mul_left _ ((show i%(e*r) = m%(e*r) from hm) ▸ Nat.mod_le _ _)
  have hsub : h*i = h*(i%(e*r)) + e*(h*r*(i/(e*r))) := by
    calc
      _ = h * (i%(e*r) + (e*r)*(i/(e*r))) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hbase : e*(h*r*(u/r)) = e*(h*u) := by
    rw [mul_assoc h r (u/r),Nat.mul_div_cancel' hru]
  apply (padicValInt_dvd_iff _ _).mpr
  right
  apply Nat.le_of_mul_le_mul_left _ he
  rw [Nat.mul_sub,Nat.mul_sub,hbase]
  omega

lemma divisibility_of_no_resgap (he : 0 < e) (hru : r ∣ u)
    (hx : Lower p e h (e*(h*u)) A)
    (hg : ∀ k, badLayer e h r k (form p e h (e*(h*u)+k) A) = 0) :
    ∀ i, (p:ℤ)^(h*r*(u/r-i/(e*r))) ∣ A.coeff i := by
  intro i
  by_cases hi : A.coeff i = 0
  · simp [hi]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hx i hi)
  apply dvd_of_resgood he hru _ hk
  by_contra hn
  have hz := badLayer_zero_iff.mp (hg k) i hn
  rw [coeff_form] at hz
  exact part_ne_iff.mpr ⟨hi,hk⟩ hz

#print axioms no_resgap
#print axioms divisibility_of_no_resgap
end Trinomial.LocalBlock8
