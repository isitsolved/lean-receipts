import SpectrumDense

namespace DMatch.Spectrum
open Graph Sharp Classical
noncomputable section
set_option autoImplicit false
variable {n d p q g m r : Nat}

/-- The optimal covered-vertex predicate and the list-of-edges convention agree. -/
theorem edgeOpt {G : Graph (Fin n)} (b : ∃ P, G.Best allV P ∧ G.c P = 2*m) :
    ∃ L, G.IsMatching L ∧ L.length = m ∧ ∀ T, G.IsMatching T → T.length ≤ m := by
  obtain ⟨P,t,s⟩ := b
  obtain ⟨L,h,_,l⟩ := G.realize t.1
  refine ⟨L,h,by omega,?_⟩
  intro T ht
  obtain ⟨Q,c,_,z⟩ := fromEdges G ht
  have := t.2.2 Q c (fun _ _ => trivial)
  omega

theorem ofCertificate {G : Graph (Fin n)} (a : Certificate G d p q m r) : Real G d p q m r :=
  ⟨a.enum,a.order,a.low,a.attained,fun C _ h => a.cap C h,edgeOpt a.matching,a.dominating⟩

/-- Every graph in the parameter class satisfies the bound; and the SAME
bound is achieved for each triple by a graph of diameter at most two. -/
theorem exactMinimum (hd : 1 ≤ d) (hp : 1 ≤ p) (q : Nat) :
    (∀ {n m r : Nat} (G : Graph (Fin n)), Real G d p q m r → r + gapValue d p q ≤ m) ∧
    (∃ (n m r : Nat) (G : Graph (Fin n)), Real G d p q m r ∧
      (∀ x y, x = y ∨ G.E x y ∨ ∃ z, G.E x z ∧ G.E z y) ∧
      m = r + gapValue d p q) := by
  refine ⟨fun _ a => lower hd hp a,?_⟩
  obtain ⟨j,k,l,G,A,eq⟩ := Sharp.all hd hp q
  exact ⟨j,k,l,G,ofCertificate A,A.close,eq⟩

#print DMatch.Spectrum.Real
#check @DMatch.Spectrum.exactMinimum
#print axioms DMatch.Spectrum.dense
#print axioms DMatch.Spectrum.short
#print axioms DMatch.Spectrum.edgeOpt
#print axioms DMatch.Spectrum.exactMinimum
end
end DMatch.Spectrum
