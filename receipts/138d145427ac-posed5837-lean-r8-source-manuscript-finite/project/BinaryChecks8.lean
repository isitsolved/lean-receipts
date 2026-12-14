import RowFull8

/-! Explicit certificates in F₂[X]. The large exponents are computed by
successive squarings modulo the displayed polynomial. All divisions and
Bézout identities are verified by the kernel. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

private lemma binary_two : (2 : (ZMod 2)[X]) = 0 := by
  simpa using (CharP.cast_eq_zero ((ZMod 2)[X]) 2)

private lemma binary_step {P A B : (ZMod 2)[X]} {n : ℕ}
    (h : P ∣ X^n-A) (hs : P ∣ A^2-B) : P ∣ X^(n*2)-B := by
  rw [pow_mul]
  convert dvd_add (dvd_mul_of_dvd_left h (X^n+A)) hs using 1
  ring

private lemma binary_coprime {P A B : (ZMod 2)[X]} {n : ℕ}
    (h : P ∣ X^n-A) (U V : (ZMod 2)[X]) (hb : U*P+V*(A-B)=1) :
    IsCoprime P (X^n-B) := by
  obtain ⟨D,hD⟩ := h
  refine ⟨U-V*D,V,?_⟩
  linear_combination hb + V*hD

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def residue8 : (ZMod 2)[X] := X^12 + X^11 + X^8 + X^6 + X^4 + X^3 + X^2 + X + 1

theorem binary_factor_eight : (X^17+X^16+1 : (ZMod 2)[X]) = residue8 * (X^5 + X + 1) := by
  unfold residue8
  linear_combination ( - X^13 - X^12 - X^11 - X^9 - X^8 - X^7 - X^6 - X^5 - X^4 - X^3 - X^2 - X) * binary_two

theorem residue8_degree : residue8.Monic ∧ residue8.natDegree = 12 := by
  unfold residue8
  constructor
  · monicity!
  · compute_degree!

theorem certificate8 :
    IsCoprime residue8 (X^16-X) ∧
    IsCoprime residue8 (X^64-X) ∧
    residue8 ∣ X^4096-X := by
  have h0 : residue8 ∣ X^1-X := by simp
  have h1 : residue8 ∣ X^2-(X^2) := by
    apply binary_step (B:=X^2) h0
    refine ⟨0,?_⟩
    unfold residue8
    ring
  have h2 : residue8 ∣ X^4-(X^4) := by
    apply binary_step (B:=X^4) h1
    refine ⟨0,?_⟩
    unfold residue8
    ring
  have h3 : residue8 ∣ X^8-(X^8) := by
    apply binary_step (B:=X^8) h2
    refine ⟨0,?_⟩
    unfold residue8
    ring
  have h4 : residue8 ∣ X^16-(X^11 + X^7 + X^6 + X^3 + X) := by
    apply binary_step (B:=X^11 + X^7 + X^6 + X^3 + X) h3
    refine ⟨X^4 + X^3 + X^2 + X,?_⟩
    unfold residue8
    linear_combination ( - X^15 - X^14 - X^13 - X^12 - X^11 - X^10 - X^9 - X^8 - 2*X^7 - 2*X^6 - 2*X^5 - 2*X^4 - 2*X^3 - X^2 - X) * binary_two
  have g4 : IsCoprime residue8 (X^16-X) := by
    apply binary_coprime h4 (X^9 + X^8 + X^6 + X + 1) (X^10 + X^8 + X^7 + X^6 + X^2)
    unfold residue8
    linear_combination (X^21 + X^20 + X^19 + X^18 + 2*X^17 + X^16 + X^15 + 2*X^14 + 3*X^13 + 3*X^12 + 2*X^11 + 2*X^10 + 3*X^9 + 2*X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + X) * binary_two
  have h5 : residue8 ∣ X^32-(X^11 + X^10 + X^9 + X^8 + X^6 + X^5 + X^4 + X + 1) := by
    apply binary_step (B:=X^11 + X^10 + X^9 + X^8 + X^6 + X^5 + X^4 + X + 1) h4
    refine ⟨X^10 + X^9 + X^8 + X^7 + X^5 + X^4 + X^3 + 1,?_⟩
    unfold residue8
    linear_combination ( - X^21 - X^20 - X^19 - 2*X^16 - 2*X^15 - X^13 - X^12 - 4*X^11 - 2*X^10 - 2*X^9 - 2*X^8 - X^7 - 2*X^6 - 2*X^5 - X^4 - X^3 - X - 1) * binary_two
  have h6 : residue8 ∣ X^64-(X^11 + X^10 + X^6 + X^5 + X^3 + 1) := by
    apply binary_step (B:=X^11 + X^10 + X^6 + X^5 + X^3 + 1) h5
    refine ⟨X^10 + X^9 + X^5 + X^4 + X^2,?_⟩
    unfold residue8
    linear_combination (X^20 + 2*X^19 + X^18 + X^17 + X^16 + 2*X^15 + 2*X^14 + X^12 + X^11 + X^10 + 2*X^9 - X^3 + X) * binary_two
  have g6 : IsCoprime residue8 (X^64-X) := by
    apply binary_coprime h6 (X^9 + X^8 + X^5 + X^4) (X^10 + X^9 + X^2 + X + 1)
    unfold residue8
    linear_combination (X^21 + 2*X^20 + X^19 + X^17 + 2*X^16 + 2*X^15 + X^14 + 2*X^13 + 3*X^12 + 2*X^11 + 2*X^10 + 2*X^9 + 2*X^8 + 2*X^7 + 2*X^6 + 2*X^5 + X^4) * binary_two
  have h7 : residue8 ∣ X^128-(X^11 + X^10 + X^8 + X^5 + X^3 + X^2 + X) := by
    apply binary_step (B:=X^11 + X^10 + X^8 + X^5 + X^3 + X^2 + X) h6
    refine ⟨X^10 + X^9 + X^6 + X^4 + 1,?_⟩
    unfold residue8
    linear_combination ( - X^18 + X^16 - 2*X^12 - X^10 - X^8 - X^7 - X^4 - X^2 - X) * binary_two
  have h8 : residue8 ∣ X^256-(X^11 + X^10 + X^7 + X^5 + X^3 + X^2 + X) := by
    apply binary_step (B:=X^11 + X^10 + X^7 + X^5 + X^3 + X^2 + X) h7
    refine ⟨X^10 + X^9 + X^6 + X^3 + X^2 + X,?_⟩
    unfold residue8
    linear_combination (X^19 - X^17 + X^16 - X^14 + X^13 - X^10 - X^9 - X^7 - X^5 - X^3 - X^2 - X) * binary_two
  have h9 : residue8 ∣ X^512-(X^11 + X^9 + X^7 + X^6 + X^5 + X^4 + X^3 + 1) := by
    apply binary_step (B:=X^11 + X^9 + X^7 + X^6 + X^5 + X^4 + X^3 + 1) h8
    refine ⟨X^10 + X^9 + X^6 + X^4 + X^2 + X + 1,?_⟩
    unfold residue8
    linear_combination ( - X^11 - X^10 - X^9 - X^7 - X^6 - X^5 - X^4 - X^3 - X^2 - X - 1) * binary_two
  have h10 : residue8 ∣ X^1024-(X^9 + X^7 + X^5 + X^4 + X^3 + X^2 + X + 1) := by
    apply binary_step (B:=X^9 + X^7 + X^5 + X^4 + X^3 + X^2 + X + 1) h9
    refine ⟨X^10 + X^9 + X^8 + X^7 + X^6 + X,?_⟩
    unfold residue8
    linear_combination ( - X^21 - X^19 + X^16 + X^15 + X^14 + X^11 + X^6 - X^2 - X) * binary_two
  have h11 : residue8 ∣ X^2048-(X^9 + X^8 + 1) := by
    apply binary_step (B:=X^9 + X^8 + 1) h10
    refine ⟨X^6 + X^5 + X^4 + X^3 + X^2,?_⟩
    unfold residue8
    linear_combination ( - X^17 - X^15 + X^12 + X^11 + X^10 + X^9 + X^7 + X^5 + X^4 + X^3 + X^2 + X) * binary_two
  have h12 : residue8 ∣ X^4096-(X) := by
    have hs := binary_step (B:=X) h11
    rw [show (2048:ℕ)*2 = 4096 by decide] at hs
    refine hs ?_
    refine ⟨X^6 + X^5 + X^2 + 1,?_⟩
    unfold residue8
    linear_combination ( - X^14 - X^13 - X^12 - X^11 - X^10 - X^8 - X^7 - 2*X^6 - X^5 - X^4 - X^3 - X^2 - X) * binary_two
  exact ⟨g4,g6,h12⟩

def residue10 : (ZMod 2)[X] := X^21 + X^20 + 1

theorem certificate10 :
    IsCoprime residue10 (X^4-X) ∧
    residue10 ∣ X^16384-X := by
  have h0 : residue10 ∣ X^1-X := by simp
  have h1 : residue10 ∣ X^2-(X^2) := by
    apply binary_step (B:=X^2) h0
    refine ⟨0,?_⟩
    unfold residue10
    ring
  have h2 : residue10 ∣ X^4-(X^4) := by
    apply binary_step (B:=X^4) h1
    refine ⟨0,?_⟩
    unfold residue10
    ring
  have g2 : IsCoprime residue10 (X^4-X) := by
    apply binary_coprime h2 (X^3 + X + 1) (X^20 + X^19 + X^18 + X^17 + X^15 + X^14 + X^12 + X^11 + X^9 + X^8 + X^6 + X^5 + X^3 + X^2 + 1)
    unfold residue10
    linear_combination (X^24 + X^23 + X^22 + X^21) * binary_two
  have h3 : residue10 ∣ X^8-(X^8) := by
    apply binary_step (B:=X^8) h2
    refine ⟨0,?_⟩
    unfold residue10
    ring
  have h4 : residue10 ∣ X^16-(X^16) := by
    apply binary_step (B:=X^16) h3
    refine ⟨0,?_⟩
    unfold residue10
    ring
  have h5 : residue10 ∣ X^32-(X^20 + X^11 + X^10 + X^9 + X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + X + 1) := by
    apply binary_step (B:=X^20 + X^11 + X^10 + X^9 + X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + X + 1) h4
    refine ⟨X^11 + X^10 + X^9 + X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + X + 1,?_⟩
    unfold residue10
    linear_combination ( - X^31 - X^30 - X^29 - X^28 - X^27 - X^26 - X^25 - X^24 - X^23 - X^22 - X^21 - X^20 - X^11 - X^10 - X^9 - X^8 - X^7 - X^6 - X^5 - X^4 - X^3 - X^2 - X - 1) * binary_two
  have h6 : residue10 ∣ X^64-(X^20 + X^19 + X^17 + X^15 + X^13 + X^11 + X^9 + X^7 + X^5 + X^3 + 1) := by
    apply binary_step (B:=X^20 + X^19 + X^17 + X^15 + X^13 + X^11 + X^9 + X^7 + X^5 + X^3 + 1) h5
    refine ⟨X^19 + X^18 + X^17 + X^16 + X^15 + X^14 + X^13 + X^12 + X^11 + X^10 + X^9 + X^8 + X^7 + X^6 + X^5 + X^4 + X^3 + X^2,?_⟩
    unfold residue10
    linear_combination ( - X^39 - X^38 - X^37 - X^36 - X^35 - X^34 - X^33 - X^32 + X^22 + 2*X^21 + 2*X^20 + X^19 + 2*X^18 + 2*X^17 + 3*X^16 + 3*X^15 + 4*X^14 + 4*X^13 + 5*X^12 + 5*X^11 + 5*X^10 + 4*X^9 + 4*X^8 + 3*X^7 + 3*X^6 + 2*X^5 + 2*X^4 + X^3 + X^2 + X) * binary_two
  have h7 : residue10 ∣ X^128-(X^19 + X^14 + X^13 + X^12 + X^11 + X^6 + X^5 + X^4 + X^3 + X^2 + 1) := by
    apply binary_step (B:=X^19 + X^14 + X^13 + X^12 + X^11 + X^6 + X^5 + X^4 + X^3 + X^2 + 1) h6
    refine ⟨X^19 + X^18 + X^13 + X^12 + X^11 + X^10 + X^5 + X^4 + X^3 + X^2,?_⟩
    unfold residue10
    linear_combination (X^37 + X^36 + X^35 + X^34 + X^32 + 2*X^30 + X^29 + 3*X^28 + X^27 + 3*X^26 + 3*X^24 + 4*X^22 + 5*X^20 + 3*X^18 + X^17 + 3*X^16 + X^15 + 2*X^14 + X^12 + X^10 + X^9 + X^8 + X^7 - X^4 - X^2) * binary_two
  have h8 : residue10 ∣ X^256-(X^20 + X^17 + X^16 + X^15 + X^14 + X^13 + X^11 + X^9 + X^6 + X^5 + X) := by
    apply binary_step (B:=X^20 + X^17 + X^16 + X^15 + X^14 + X^13 + X^11 + X^9 + X^6 + X^5 + X) h7
    refine ⟨X^17 + X^16 + X^15 + X^14 + X^13 + X^12 + X^11 + X^10 + X^9 + X^8 + X^5 + X^4 + X + 1,?_⟩
    unfold residue10
    linear_combination ( - X^37 - X^36 - X^35 - X^34 - X^29 + X^27 + X^26 + 2*X^25 + 2*X^24 + 2*X^23 + X^22 + 3*X^19 + 3*X^18 + 3*X^17 + 3*X^16 + 2*X^15 + 2*X^14 + X^13 + X^12 + X^11 + X^10 + X^9 + 2*X^8 + 2*X^7 + 2*X^6 + X^5 + X^4 + X^3 + X^2 - X) * binary_two
  have h9 : residue10 ∣ X^512-(X^20 + X^19 + X^17 + X^16 + X^15 + X^14 + X^12 + X^11 + X^7 + X^6 + X^2 + X + 1) := by
    apply binary_step (B:=X^20 + X^19 + X^17 + X^16 + X^15 + X^14 + X^12 + X^11 + X^7 + X^6 + X^2 + X + 1) h8
    refine ⟨X^19 + X^18 + X^17 + X^16 + X^15 + X^14 + X^11 + X^10 + X^7 + X^6 + X + 1,?_⟩
    unfold residue10
    linear_combination ( - X^39 - X^38 + X^34 + 2*X^33 + X^32 + 2*X^31 + 2*X^30 + 3*X^29 + 2*X^28 + X^27 + 3*X^26 + 3*X^25 + 2*X^24 + 2*X^23 + 3*X^22 + 2*X^21 + 2*X^20 + X^19 + 2*X^18 + X^17 + X^16 + X^15 + X^14 + X^12 + X^10 - X - 1) * binary_two
  have h10 : residue10 ∣ X^1024-(X^19 + X^18 + X^14 + X^13 + X^9 + X^8 + X^4 + X^3 + 1) := by
    apply binary_step (B:=X^19 + X^18 + X^14 + X^13 + X^9 + X^8 + X^4 + X^3 + 1) h9
    refine ⟨X^19 + X^18 + X^13 + X^12 + X^9 + X^8 + X^3 + X^2,?_⟩
    unfold residue10
    linear_combination (X^37 + 2*X^36 + 2*X^35 + 2*X^34 + X^33 + 2*X^32 + 4*X^31 + 2*X^30 + X^29 + 2*X^28 + 3*X^27 + 4*X^26 + 2*X^25 + X^24 + 2*X^23 + 3*X^22 + 4*X^21 + 3*X^20 + 2*X^19 + 3*X^18 + 4*X^17 + 3*X^16 + 2*X^15 + 2*X^14 + 2*X^13 + 2*X^12 + X^11 + X^8 + 2*X^7 + X^6 + X^2 + X) * binary_two
  have h11 : residue10 ∣ X^2048-(X^18 + X^17 + X^8 + X^7 + 1) := by
    apply binary_step (B:=X^18 + X^17 + X^8 + X^7 + 1) h10
    refine ⟨X^17 + X^16 + X^7 + X^6,?_⟩
    unfold residue10
    linear_combination (X^33 + 2*X^32 + X^31 + X^28 + 2*X^27 + X^26 + 2*X^23 + 4*X^22 + 2*X^21 + X^19 + 2*X^18 + 2*X^17 + X^16 + X^14 + 2*X^13 + 2*X^12 + X^11 + X^9 + X^8 + X^4 + X^3) * binary_two
  have h12 : residue10 ∣ X^4096-(X^16 + X^15 + 1) := by
    apply binary_step (B:=X^16 + X^15 + 1) h11
    refine ⟨X^15 + X^14,?_⟩
    unfold residue10
    linear_combination (X^26 + 2*X^25 + X^24 + X^18 + X^17 + X^8 + X^7) * binary_two
  have h13 : residue10 ∣ X^8192-(X^11 + X^10 + 1) := by
    apply binary_step (B:=X^11 + X^10 + 1) h12
    refine ⟨X^11 + X^10,?_⟩
    unfold residue10
    linear_combination (X^16 + X^15 - X^11 - X^10) * binary_two
  have h14 : residue10 ∣ X^16384-(X) := by
    have hs := binary_step (B:=X) h13
    rw [show (8192:ℕ)*2 = 16384 by decide] at hs
    refine hs ?_
    refine ⟨X + 1,?_⟩
    unfold residue10
    linear_combination (X^11 + X^10 - X) * binary_two
  exact ⟨g2,h14⟩

#print axioms certificate8
#print axioms certificate10
end Trinomial.FiniteApplication
