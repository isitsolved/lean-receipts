import Extreme
import SpectrumSparse

/-! The entire integer spectrum, with connected, order-efficient witnesses. -/
namespace DMatch.Spectrum
open Graph Classical
noncomputable section
set_option autoImplicit false
variable {n d p q g m r : Nat}

def HasEdge (G : Graph (Fin n)) : Prop := ∃ x y, G.E x y ∧ G.Dom allV (two x y)

/-- A single construction statement, with the exact number of vertices. -/
theorem realizeEvery (hd : 1 ≤ d) (hp : 1 ≤ p) (h : gapValue d p q ≤ g) :
    ∃ G : Graph (Fin (2*(g+2)+q)), Real G d p q (g+2) 2 ∧ HasEdge G ∧ Short G := by
  by_cases small : g+2 < d
  · obtain ⟨G,c,x,y,e,s⟩ := dense hd hp h small
    exact ⟨G,ofCertificate c,⟨x,y,e,s⟩,short e s⟩
  obtain ⟨G,enum,lo,mn,cl,⟨x,y,e,s⟩,mat,dom⟩ :=
    sparse (m:=g+2) hd (by omega) (by omega) q
  have cap : G.CapClique allV (p+1) := by
    intro C _ c; have := cl C c; omega
  exact ⟨G,⟨enum,rfl,lo,mn,cap,edgeOpt mat,dom⟩,⟨x,y,e,s⟩,short e s⟩

/-- Integer subtraction, so that even negative proposed gaps are tested. -/
def Possible (d p q : Nat) (z : Int) : Prop :=
  ∃ (n m r : Nat) (G : Graph (Fin n)), Real G d p q m r ∧ (m : Int) - (r : Int) = z

def Tight (d p q : Nat) (z : Int) : Prop :=
  ∃ (n m : Nat) (G : Graph (Fin n)), Real G d p q m 2 ∧ HasEdge G ∧ Short G ∧
    (m : Int) - 2 = z ∧ (n : Int) = 2*(z+2)+q

/-- The attainable gaps are the same integer ray in the full class and
in the smaller class with a dominating edge, gamma = 2 and diameter <= 3. -/
theorem fullSpectrum (hd : 1 ≤ d) (hp : 1 ≤ p) (q : Nat) (z : Int) :
    (Possible d p q z ↔ (gapValue d p q : Int) ≤ z) ∧
    (Tight d p q z ↔ (gapValue d p q : Int) ≤ z) := by
  have f : Possible d p q z → (gapValue d p q : Int) ≤ z := by
    rintro ⟨_,_,_,G,a,h⟩; have := lower hd hp a; omega
  have t : (gapValue d p q : Int) ≤ z → Tight d p q z := by
    intro h
    obtain ⟨G,a,b,c⟩ := realizeEvery (g:=z.toNat) (q:=q) hd hp (by omega)
    exact ⟨_,_,G,a,b,c,by omega,by omega⟩
  have u : Tight d p q z → Possible d p q z := by
    rintro ⟨_,_,G,a,_,_,h,_⟩; exact ⟨_,_,2,G,a,by omega⟩
  exact ⟨⟨f,fun h => u (t h)⟩,⟨fun h => f (u h),t⟩⟩

/-- With no single dominating vertex (gamma >= 2), the feasible orders are
exactly the integers of the required parity from the displayed threshold. -/
theorem orderCriterion (hd : 1 ≤ d) (hp : 1 ≤ p) (q n : Nat) :
    (∃ (m r : Nat) (G : Graph (Fin n)), Real G d p q m r ∧ 2 ≤ r) ↔
      n % 2 = q % 2 ∧ 2*(gapValue d p q + 2)+q ≤ n := by
  constructor
  · rintro ⟨m,r,G,a,h⟩
    have := lower hd hp a; have := a.order; omega
  · rintro ⟨par,sz⟩
    let g := (n-q)/2-2
    have h : gapValue d p q ≤ g := by unfold g; omega
    have eq : n = 2*(g+2)+q := by unfold g; omega
    obtain ⟨G,c,_,_⟩ := realizeEvery hd hp h
    rw [eq]; exact ⟨_,_,G,c,Nat.le_refl _⟩

#check @DMatch.Spectrum.fullSpectrum
#check @DMatch.Spectrum.orderCriterion
#print axioms DMatch.Spectrum.realizeEvery
#print axioms DMatch.Spectrum.fullSpectrum
#print axioms DMatch.Spectrum.orderCriterion
end
end DMatch.Spectrum
