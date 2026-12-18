import UniformOrder
import Plain

/-! Uniform bound for graphs enumerated without repetitions. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- The natural-number expression is the positive ceiling. -/
theorem ceilFacts {p d : Nat} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    let a := (d+p-1)/p
    1 ≤ a ∧ p*(a-1) < d ∧ d ≤ p*a ∧ a ≤ d := by
  let a := (d+p-1)/p
  have pos : 1 ≤ a := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul]; omega)
  have b : a*p ≤ d+p-1 := Nat.div_mul_le_self _ _
  have h : d+p-1 < (a+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self a)
  rw [Nat.add_mul,Nat.one_mul] at h
  have minus : p*(a-1) < d := by rw [Nat.mul_comm,Nat.sub_mul,Nat.one_mul]; omega
  have t := Nat.mul_le_mul_right (a-1) hp
  rw [Nat.one_mul] at t
  exact ⟨pos,minus,by change d ≤ p*a; rw [Nat.mul_comm]; omega,by change a ≤ d; omega⟩

/-- Direct order form in every case, including minimum degree one. -/
theorem allOrder {p d : Nat} (ne : ∃ x : α, allV x) (lo : G.Low allV d)
    (hd : 1 ≤ d) (hp : 1 ≤ p) (cap : G.CapClique allV (p+1)) :
    ∃ D, G.Dom allV D ∧ 2*G.c D + (d+(d+p-1)/p) ≤ G.c allV + 4 := by
  obtain ⟨_,lt,_,ad⟩ := ceilFacts hp hd
  by_cases small : d = 1
  · obtain ⟨D,f,c⟩ := G.halfLive allV
    have b : G.c (G.live allV) ≤ G.c allV := G.cap _
    exact ⟨D,fun _ v => f ⟨v,G.near lo v hd⟩,by omega⟩
  by_cases oneP : p = 1
  · subst p
    obtain ⟨D,f,b⟩ := G.orderBound (G.capTwo cap) lo (by omega) ne
    exact ⟨D,f,by omega⟩
  exact G.uniformOrder ne lo (by omega) (by omega) lt cap

/-- No connectivity, parity, degree-regularity, or matching-size restriction. -/
theorem uniform {p : Nat} (ne : ∃ x : α, allV x) (ni : ∀ x, ∃ y, G.E x y)
    (hp : 1 ≤ p) (cap : G.CapClique allV (p+1)) :
    ∃ (D : S α) (M : List (α × α)), G.Dom allV D ∧ G.IsMatching M ∧
      G.c D + (G.minDegree + (G.minDegree+p-1)/p)/2 ≤ M.length + 2 := by
  obtain ⟨lo,hd⟩ := G.positiveDegree ne ni
  obtain ⟨P,m⟩ := G.best allV
  obtain ⟨M,em,_,count⟩ := G.realize m.1
  by_cases gap : G.c P + 2 ≤ G.c allV
  · obtain ⟨D,f,b⟩ := G.plainAt lo hd m gap
    obtain ⟨_,_,_,ad⟩ := ceilFacts hp hd
    exact ⟨D,M,f,em,by omega⟩
  obtain ⟨D,f,b⟩ := G.allOrder ne lo hd hp cap
  exact ⟨D,M,f,em,by omega⟩
end
end DMatch.Graph
