import FourHardTable
open Finset
namespace H17Proof

set_option maxHeartbeats 0 in
lemma hardListThree : ∀ (i : Fin 30) (d : Fin 2),
    5 + 2*i.val + 2*(d.val+1) ≤ 63 →
    (![1,3,5+2*i.val,5+2*i.val+2*(d.val+1)] : FourNat) ∈ hardSupports := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma hardListConsecutive : ∀ i : Fin 30, 9 + 2*i.val ≤ 63 →
    (![1,5+2*i.val,7+2*i.val,9+2*i.val] : FourNat) ∈ hardSupports := by
  decide +kernel

lemma hardListOfShape (a b c : ℤ) (la : 3 ≤ a) (ab : a < b) (bc : b < c)
    (hi : c ≤ 63) (oa : a%2=1) (ob : b%2=1)
    (hard : hardFour a b c) :
    (![1,a.toNat,b.toNat,c.toNat] : FourNat) ∈ hardSupports := by
  rcases hard with ⟨rfl, e|e⟩ | ⟨lo,e,f⟩
  · let i : Fin 30 := ⟨((b-5)/2).toNat,by omega⟩
    have hb : 5+2*i.val = b.toNat := by dsimp [i]; omega
    have hc : 5+2*i.val+2*((0 : Fin 2).val+1) = c.toNat := by
      change 5+2*i.val+2 = c.toNat
      omega
    have hres := hardListThree i 0 (by omega)
    rw [hc, hb] at hres
    exact hres
  · let i : Fin 30 := ⟨((b-5)/2).toNat,by omega⟩
    have hb : 5+2*i.val = b.toNat := by dsimp [i]; omega
    have hc : 5+2*i.val+2*((1 : Fin 2).val+1) = c.toNat := by
      change 5+2*i.val+4 = c.toNat
      omega
    have hres := hardListThree i 1 (by omega)
    rw [hc, hb] at hres
    exact hres
  · let i : Fin 30 := ⟨((a-5)/2).toNat,by omega⟩
    have ha : 5+2*i.val = a.toNat := by dsimp [i]; omega
    have hb : 7+2*i.val = b.toNat := by omega
    have hc : 9+2*i.val = c.toNat := by omega
    simpa only [ha,hb,hc] using hardListConsecutive i (by omega)

theorem fourNormalized {A : Finset ℕ} {u : ℤ} (h : Constraints A u)
    (sz : (support A u).card = 4) : Goal A := by
  rcases fourSupport_shape h sz with done | ⟨a,b,c,la,ab,bc,hi,oa,ob,oc,hS,hard⟩
  · exact done
  let s : FourNat := ![1,a.toNat,b.toNat,c.toNat]
  have listed : s ∈ hardSupports := hardListOfShape _ _ _ la ab bc hi oa ob hard
  have aa : (a.toNat : ℤ) = a := by omega
  have bb : (b.toNat : ℤ) = b := by omega
  have cc : (c.toNat : ℤ) = c := by omega
  let m : FourNat := fun i => (bucket A u (s i)).card
  have aa' : (s 1 : ℤ) = a := aa
  have bb' : (s 2 : ℤ) = b := bb
  have cc' : (s 3 : ℤ) = c := cc
  have all (i : Fin 4) : (s i : ℤ) ∈ support A u := by
    fin_cases i
    · exact h.anchor
    · change (s 1 : ℤ) ∈ support A u; rw [aa',hS]; simp
    · change (s 2 : ℤ) ∈ support A u; rw [bb',hS]; simp
    · change (s 3 : ℤ) ∈ support A u; rw [cc',hS]; simp
  have e := h.count
  rw [hS,sum_insert (by simp; omega),sum_insert (by simp; omega),sum_pair (by omega)] at e
  have tot : m 0 + m 1 + m 2 + m 3 = 17 := by
    have s0 : (s 0 : ℤ) = 1 := rfl
    simpa only [m,s0,aa',bb',cc',add_assoc] using e
  apply hardSupportsOK s listed m tot (fun i => (h.maxAtOne _ (all i)).1)
    (fun i => (h.maxAtOne _ (all i)).2) h.cap A u
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact le_rfl

theorem H17_four (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1) (size : (support A 1).card = 4) :
    Goal A := by
  by_contra no
  obtain ⟨u,h⟩ := necessary A hc odd no
  exact no (fourNormalized h ((support_card A u h.unit).trans size))

#print axioms H17_four
end H17Proof
