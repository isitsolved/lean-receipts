import Polynomial

namespace H17Proof
open Finset

def tri : List ℤ := [-1,0,1]

def testRelations (L : List Vec) (r : Vec) : Bool :=
  tri.all fun a => tri.all fun b => tri.all fun c =>
  tri.all fun d => tri.all fun e => tri.all fun f =>
    if (a*r 0 + (b*r 1 + (c*r 2 + (d*r 3 + (e*r 4 + f*r 5))))) % 128 = 0 then
      let v : Vec := ![a,b,c,d,e,f]
      decide (∀ i, v i = 0) || L.any fun w =>
        decide (∀ i, v i = w i) || decide (∀ i, -v i = w i)
    else true

theorem relations_sound {L : List Vec} {r : Vec} (ok : testRelations L r = true) :
    Covers L.toFinset r := by
  intro v hv nz h
  have m (i : Fin 6) : v i ∈ tri := by
    have := hv i
    simp only [tri,List.mem_cons,List.not_mem_nil,or_false]
    omega
  unfold testRelations at ok
  simp only [List.all_eq_true] at ok
  specialize ok _ (m 0) _ (m 1) _ (m 2) _ (m 3) _ (m 4) _ (m 5)
  have eq : (![v 0,v 1,v 2,v 3,v 4,v 5] : Vec) = v := by
    funext i
    fin_cases i <;> rfl
  have he : (v 0*r 0 + (v 1*r 1 + (v 2*r 2 + (v 3*r 3 + (v 4*r 4 + v 5*r 5))))) % 128 = 0 := by
    simpa [Fin.sum_univ_succ] using h
  simp only [if_pos he,eq,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with z | ⟨w,hw,p|p⟩
  · obtain ⟨i,hi⟩ := nz
    exact (hi (z i)).elim
  · exact Or.inl (List.mem_toFinset.mpr ((funext p : v = w).symm ▸ hw))
  · exact Or.inr (List.mem_toFinset.mpr ((funext p : -v = w).symm ▸ hw))

def bucket (A : Finset ℕ) (u r : ℤ) : Finset ℤ :=
  (A.image (liftOdd u)).filter (fun z => z % 128 = r % 128)

def Sufficient (r : Vec) (e : Fin 6 → ℕ) : Prop :=
  ∀ (A : Finset ℕ) (u : ℤ), (∀ i, e i < (bucket A u (r i)).card) → Goal A

theorem certify (r : Vec) (e : Fin 6 → ℕ) (L : List Vec)
    (h : testRelations L r = true) (nd : L.Nodup)
    (len : L.length = ∑ i, e i) (nc : recCoeff L e ≠ 0) :
    Sufficient r e := by
  intro A u bounds
  let t : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  have et : ⇑t = e := Finsupp.equivFunOnFinite.apply_symm_apply e
  apply polyCase u L.toFinset r (fun i => bucket A u (r i)) _ (relations_sound h) t
  · rw [← recCoeff_correct L nd,et]
    exact nc
  · rw [List.toFinset_card_of_nodup nd,len,Finsupp.degree,← et]
    exact (sum_subset (subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.mp hi)).symm
  · rw [et]
    exact bounds
  · intro i z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact ⟨mem_image.mp hm,he⟩

#print axioms certify
end H17Proof
