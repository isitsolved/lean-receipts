import StairGenerating

namespace Stair
open Finset
noncomputable section
set_option maxHeartbeats 4200000
variable {q r a b h d : ℕ}

abbrev Offsets (h d : ℕ) := {j : ℤ // j*(j+d) ≤ h}

theorem offset_bound (j : Offsets h d) :
    -((h:ℤ)+d) ≤ j.val ∧ j.val ≤ h := by
  have he := j.property
  constructor
  · by_contra! hn
    have h₁ : 1 ≤ -j.val := by omega
    have h₂ : (h:ℤ)+1 ≤ -(j.val+d) := by omega
    nlinarith only [he,mul_le_mul h₁ h₂ (by omega) (by omega)]
  · by_contra! hn
    have h₁ : (h:ℤ)+1 ≤ j.val := by omega
    have h₂ : 1 ≤ j.val+d := by omega
    nlinarith only [he,mul_le_mul h₁ h₂ (by omega) (by omega)]

instance (h d : ℕ) : Fintype (Offsets h d) := by
  let f : Offsets h d → Fin (2*h+d+1) :=
    fun j => ⟨(j.val+h+d).toNat,by have := offset_bound j;omega⟩
  apply Fintype.ofInjective f
  intro x y he
  have he' := congrArg Fin.val he
  have := offset_bound x
  have := offset_bound y
  simp only [f] at he'
  exact Subtype.ext (by omega)

def slack (j : Offsets h d) : ℕ := ((h:ℤ) - j.val*(j.val+d)).toNat

def lift4 (j : Offsets h d) (x : Four (slack j)) : Blocks h d := by
  have he := j.property
  have hc := x.property.2
  unfold slack at hc
  refine ⟨(j.val,x.val),x.property.1,?_⟩
  dsimp only
  omega

abbrev Family (h d : ℕ) := Σ j : Offsets h d, Directed (@adjacent4 (slack j))

def blockEdge (x : Family h d) : Directed (YAdj (h:=h) (d:=d)) :=
  ⟨(lift4 x.1 x.2.val.1,lift4 x.1 x.2.val.2),rfl,x.2.property⟩

theorem blockEdgeBijection (h d : ℕ) : Function.Bijective (@blockEdge h d) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have e : i.val=j.val := congrArg (fun t => t.val.1.val.1) he
    have e' : i=j := Subtype.ext e
    subst j
    have hx : x.val.1.val=y.val.1.val := congrArg (fun t => t.val.1.val.2) he
    have hy : x.val.2.val=y.val.2.val := congrArg (fun t => t.val.2.val.2) he
    have hxy : x=y := Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
    rw [hxy]
  · rintro ⟨⟨x,y⟩,e,hxy⟩
    change x.val.1=y.val.1 at e
    have hx := x.property.2
    have hy := y.property.2
    rw [←e] at hy
    let j : Offsets h d := ⟨x.val.1,by omega⟩
    have h₁ : x.val.2.card=slack j := by simp only [slack,j];omega
    have h₂ : y.val.2.card=slack j := by omega
    let X : Four (slack j) := ⟨x.val.2,x.property.1,h₁⟩
    let Y : Four (slack j) := ⟨y.val.2,y.property.1,h₂⟩
    refine ⟨⟨j,⟨(X,Y),hxy⟩⟩,Subtype.ext ?_⟩
    exact Prod.ext rfl (Subtype.ext (Prod.ext e rfl))

theorem double_count4 (n : ℕ) : countD (@adjacent4 n) = 2*count4 n := by
  cases n with
  | zero =>
    haveI : IsEmpty (Directed (@adjacent4 0)) := by
      constructor
      rintro ⟨⟨x,y⟩,he⟩
      change difference x.val y.val = 2 at he
      rw [card_eq_zero.mp x.property.2,card_eq_zero.mp y.property.2] at he
      simp [difference] at he
    simp [count4,countD]
  | succ n =>
    unfold countD
    rw [Nat.card_congr (Equiv.ofBijective _ (fork_bijective n)).symm,predecessor_count,
      Nat.card_eq_fintype_card,Fintype.card_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.card_coe,offDiag_card,children_size x.property.1,double_pairs]

theorem stable_total (T : Table q r a b h d) (hv : Nonempty (Vertex q r)) (hg : Gap q r) :
    countH q = ∑ j : Offsets h d, count4 (slack j) := by
  classical
  have he : countD (YAdj (h:=h) (d:=d)) = 2 * ∑ j : Offsets h d, count4 (slack j) := by
    unfold countD
    rw [Nat.card_congr (Equiv.ofBijective _ (blockEdgeBijection h d)).symm,
      Nat.card_eq_fintype_card,Fintype.card_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Nat.card_eq_fintype_card]
    exact double_count4 _
  rw [countH,stable_card T hv hg,he]
  omega

#print axioms stable_total
end
end Stair

