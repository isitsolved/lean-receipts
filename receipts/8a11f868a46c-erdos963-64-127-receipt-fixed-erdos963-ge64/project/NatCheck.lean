import Certificate
namespace H17Proof
open Finset

abbrev Six := Fin 6 → ℕ
def digits := [0,1,2]
def asInt (r : Six) : Vec := fun i => r i
def decode (a : ℕ) : ℤ := (a : ℤ) - 1

def natTest (L : List Vec) (r : Six) : Bool :=
  digits.all fun a => digits.all fun b => digits.all fun c =>
  digits.all fun d => digits.all fun e => digits.all fun f =>
    if (a*r 0 + (b*r 1 + (c*r 2 + (d*r 3 + (e*r 4 + f*r 5))))) % 128 =
        (r 0 + (r 1 + (r 2 + (r 3 + (r 4 + r 5))))) % 128 then
      let v : Vec := ![decode a,decode b,decode c,decode d,decode e,decode f]
      decide (∀ i, v i = 0) || L.any fun w =>
        decide (∀ i, v i = w i) || decide (∀ i, -v i = w i)
    else true

theorem natSound {L : List Vec} {r : Six} (ok : natTest L r = true) :
    Covers L.toFinset (asInt r) := by
  intro v hv nz h
  let a : Six := fun i => (v i + 1).toNat
  have m (i : Fin 6) : a i ∈ digits := by
    have := hv i
    simp only [a,digits,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have av (i : Fin 6) : decode (a i) = v i := by
    have := hv i
    unfold decode a
    omega
  have prod (i : Fin 6) : v i * asInt r i = ((a i * r i : ℕ) : ℤ) - (r i : ℤ) := by
    rw [← av i]
    simp [decode,asInt,sub_mul]
  simp_rw [prod] at h
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum] at h
  have he : (∑ i, a i * r i) % 128 = (∑ i, r i) % 128 := by omega
  simp [Fin.sum_univ_succ] at he
  unfold natTest at ok
  simp only [List.all_eq_true] at ok
  specialize ok _ (m 0) _ (m 1) _ (m 2) _ (m 3) _ (m 4) _ (m 5)
  have eq : (![v 0,v 1,v 2,v 3,v 4,v 5] : Vec) = v := by
    funext i
    fin_cases i <;> rfl
  simp only [av,eq,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  split at ok
  · simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
    rcases ok with z | ⟨w,hw,p|p⟩
    · obtain ⟨i,hi⟩ := nz
      exact (hi (z i)).elim
    · exact Or.inl (List.mem_toFinset.mpr ((funext p : v = w).symm ▸ hw))
    · exact Or.inr (List.mem_toFinset.mpr ((funext p : -v = w).symm ▸ hw))
  · rename_i hn
    exact (hn (by simpa using he)).elim

theorem useNat {r : Six} {L : List Vec} (cover : Covers L.toFinset (asInt r))
    (nd : L.Nodup) (e : Six)
    (len : L.length = ∑ i, e i) (nc : recCoeff L e ≠ 0) :
    Sufficient (asInt r) e := by
  intro A u bounds
  let t : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  have et : ⇑t = e := Finsupp.equivFunOnFinite.apply_symm_apply e
  apply polyCase u L.toFinset (asInt r) (fun i => bucket A u (asInt r i)) _ cover t
  · rw [← recCoeff_correct L nd,et]
    exact nc
  · rw [List.toFinset_card_of_nodup nd,len,Finsupp.degree,← et]
    exact (sum_subset (subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.mp hi)).symm
  · rw [et]
    exact bounds
  · intro i z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact ⟨mem_image.mp hm,he⟩

#print axioms natSound
end H17Proof

