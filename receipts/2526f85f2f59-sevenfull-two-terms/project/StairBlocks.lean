import StairMax

namespace Stair
open Finset
set_option maxHeartbeats 4000000

variable {q r a b d h k : ℕ} {s : Profile} {X : Quad}

/-- Disjoint union of the four-partition graphs of sizes h - j(j+d).
A negative size gives an empty fiber. -/
abbrev Blocks (h d : ℕ) :=
  {z : ℤ × Quad // Young z.2 ∧ (z.2.card:ℤ) + z.1 * (z.1 + d) = h}

def YAdj (x y : Blocks h d) := x.val.1=y.val.1 ∧ difference x.val.2 y.val.2=2

structure Table (q r a b h d : ℕ) : Prop where
  split : r=a+b
  balance : a=b+d
  fits : h ≤ b
  total : q=tri a + tri b + h
  budget : Budget q r

theorem square_table (hk : h<k) : Table (k*k+h) (2*k-1) k (k-1) h 1 :=
  ⟨by omega,by omega,by omega,
    by rw [tri_base_square (show 0<k by omega)],square_budget hk⟩

theorem product_table (hk : h ≤ k) : Table (k*(k+1)+h) (2*k) k k h 0 :=
  ⟨by omega,by omega,hk,by nlinarith [double_tri k],product_budget hk⟩

theorem bill_imbalance (T : Table q r a b h d) (hs : corners s = r) :
    (bill s : ℤ) + h = (q:ℤ) +
      ((s false:ℤ)-a) * ((s false:ℤ)-a+d) := by
  have h₀ (k : ℕ) : 2*(tri k:ℤ) = (k:ℤ)*(k+1) := by exact_mod_cast double_tri k
  have h₁ := T.total
  have h₂ := T.split
  have h₃ := T.balance
  unfold corners at hs
  unfold bill
  have h₄ : (s true:ℤ) = a + (b:ℤ) - (s false:ℤ) := by omega
  have h₅ : (d:ℤ) = a - (b:ℤ) := by omega
  have h₆ := h₀ (s true)
  rw [h₄] at h₆
  rw [h₁,Nat.cast_add,Nat.cast_add,Nat.cast_add,h₅]
  nlinarith only [h₀ a,h₀ b,h₀ (s false),h₆]

def toBlock (T : Table q r a b h d) (x : Vertex q r) : Blocks h d := by
  have he := bill_imbalance T x.property.rank
  have hs := x.property.size
  refine ⟨((x.val.1 false:ℤ)-a,x.val.2),x.property.young,?_⟩
  change (x.val.2.card:ℤ) + ((x.val.1 false:ℤ)-a)*((x.val.1 false:ℤ)-a+d) = h
  omega

theorem same_block_iff (T : Table q r a b h d) (x y : Vertex q r) :
    (toBlock T x).val.1 = (toBlock T y).val.1 ↔ x.val.1=y.val.1 := by
  change (x.val.1 false:ℤ)-a = (y.val.1 false:ℤ)-a ↔ _
  have h₁ := x.property.rank
  have h₂ := y.property.rank
  unfold corners at h₁ h₂
  constructor
  · intro he
    funext c
    cases c <;> omega
  · intro he
    rw [he]

theorem block_range (T : Table q r a b h d) (x : Blocks h d) :
    -(a:ℤ) ≤ x.val.1 ∧ x.val.1 ≤ b := by
  have hs := x.property.2
  have hh := T.fits
  have ha := T.balance
  have hn : 0 ≤ (x.val.2.card:ℤ) := by omega
  constructor
  · by_contra! h₁
    have h₂ : 1 ≤ -x.val.1 := by omega
    have h₃ : (b:ℤ)+1 ≤ -(x.val.1 + d) := by omega
    have h₄ := mul_le_mul h₂ h₃ (by omega) (by omega)
    nlinarith
  · by_contra! h₁
    have h₂ : 1 ≤ x.val.1+d := by omega
    have h₃ : (b:ℤ)+1 ≤ x.val.1 := by omega
    have h₄ := mul_le_mul h₃ h₂ (by omega) (by omega)
    nlinarith

theorem block_bijective (T : Table q r a b h d) : Function.Bijective (toBlock T) := by
  constructor
  · intro x y he
    have h₁ := (same_block_iff T x y).mp (congrArg (fun t => t.val.1) he)
    have h₂ : x.val.2=y.val.2 := congrArg (fun t : Blocks h d => t.val.2) he
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro x
    have hr := block_range T x
    let s : Profile := fun c => if c then ((b:ℤ)-x.val.1).toNat else ((a:ℤ)+x.val.1).toNat
    have h₁ : corners s = r := by
      have := T.split
      simp [corners,s]
      omega
    have h₂ : (s false:ℤ)-a=x.val.1 := by simp [s];omega
    have h₃ : bill s + x.val.2.card=q := by
      have ht := bill_imbalance T h₁
      rw [h₂] at ht
      have := x.property.2
      omega
    have hf : ∀ c, x.val.2.card ≤ s c := fun c => by
      have := budget_fits T.budget h₁ c
      omega
    refine ⟨⟨(s,x.val.2),⟨x.property.1,hf,h₃,h₁⟩⟩,?_⟩
    exact Subtype.ext (Prod.ext h₂ rfl)

noncomputable def blockEquiv (T : Table q r a b h d) : Vertex q r ≃ Blocks h d :=
  Equiv.ofBijective _ (block_bijective T)

theorem block_adj (T : Table q r a b h d) (x y : Vertex q r) :
    YAdj (blockEquiv T x) (blockEquiv T y) ↔ Ordinary x.val.1 x.val.2 y.val.1 y.val.2 := by
  change (toBlock T x).val.1 = (toBlock T y).val.1 ∧ difference x.val.2 y.val.2 = 2 ↔ _
  rw [same_block_iff T,Ordinary]
  apply and_congr_right
  intro he
  have h₁ := x.property.size
  have h₂ := y.property.size
  rw [he] at h₁
  exact difference_two _ _ (by omega)

noncomputable def decompose (T : Table q r a b h d) (hv : Nonempty (Vertex q r)) :
    MaxPair q ≃ Blocks h d := (ferrersEquiv T.budget hv).symm.trans (blockEquiv T)

theorem decomposition (T : Table q r a b h d) (hv : Nonempty (Vertex q r)) (hg : Gap q r)
    (x y : MaxPair q) : HAdj x y ↔ YAdj (decompose T hv x) (decompose T hv y) := by
  obtain ⟨u,rfl⟩ := (ferrersEquiv T.budget hv).surjective x
  obtain ⟨v,rfl⟩ := (ferrersEquiv T.budget hv).surjective y
  simp only [decompose,Equiv.trans_apply,Equiv.symm_apply_apply,ferrers_graph,block_adj]
  exact stable u.property v.property hg

theorem square_decomposition (hk : h+2 ≤ k) :
    ∃ e : MaxPair (k*k+h) ≃ Blocks h 1, ∀ x y, HAdj x y ↔ YAdj (e x) (e y) :=
  ⟨_,decomposition (square_table (by omega : h<k)) (square_vertex (by omega)) (square_gap hk)⟩

theorem product_decomposition (hk : h+1 ≤ k) :
    ∃ e : MaxPair (k*(k+1)+h) ≃ Blocks h 0, ∀ x y, HAdj x y ↔ YAdj (e x) (e y) :=
  ⟨_,decomposition (product_table (by omega : h≤k)) (product_vertex (by omega)) (product_gap hk)⟩

#print axioms square_decomposition
#print axioms product_decomposition
end Stair

