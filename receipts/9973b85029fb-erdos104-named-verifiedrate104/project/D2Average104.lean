import D2Pair104

/-! Pay hot motion over all well-separated pairs in the full original
star, without assuming the surviving bad-edge subtable has large degree. -/
namespace Erdos104C4.FourEdge
open Erdos104.OrderDet Cusp Finset
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {I P A : Type*} {L : Finset I}
    {w : I → ℝ} {S : Finset P} {V : P → LocalOrder K}
    {s : Steps L w S 0} {D a : ℝ}

theorem weighted (pos : ∀ i∈L, 0 ≤ w i) (Y : Finset A)
    (R : I → A → Prop) (Q : I → Prop)
    (cost : ∀ x∈Y, mass L w (fun i => R i x) ≤ D)
    (hits : ∀ i∈L, Q i → a ≤ ((Y.filter (R i)).card : ℝ)) :
    a * mass L w Q ≤ Y.card * D := by
  calc
    _ ≤ ∑ x∈Y, mass L w (fun i => R i x) := by
      simp only [mass]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      by_cases h : Q i
      · rw [if_pos h]
        exact mul_le_mul_of_nonneg_right (hits i hi h) (pos i hi)
      rw [if_neg h,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pos i hi)
    _ ≤ ∑ _x∈Y, D := sum_le_sum cost
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def distinct (z : A → K) (a : A × A) := z a.1 ^ 2 ≠ z a.2 ^ 2

theorem disallow (Y : Finset A) (z : A → K) (inj : ∀ x∈Y, ∀ y∈Y, z x = z y → x=y)
    (x : A) : (Y.filter (fun y => ¬distinct z (x,y))).card ≤ 2 := by
  have single (c : K) : (Y.filter (fun y => z y = c)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy t ht
    obtain ⟨by',fy⟩ := mem_filter.mp hy
    obtain ⟨bt,ft⟩ := mem_filter.mp ht
    exact inj _ by' _ bt (fy.trans ft.symm)
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (single (z x)) (single (-z x))))
  intro y hy
  obtain ⟨by',fy⟩ := mem_filter.mp hy
  have e : (z y + z x)*(z y - z x)=0 := by
    rw [←sq_sub_sq]
    exact sub_eq_zero.mpr (not_not.mp fy).symm
  rcases mul_eq_zero.mp e with h|h
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨by',eq_neg_of_add_eq_zero_left h⟩))
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨by',sub_eq_zero.mp h⟩))

theorem many (Y : Finset A) (z : A → K) (inj : ∀ x∈Y, ∀ y∈Y, z x = z y → x=y)
    (big : 8 ≤ a) (hz : 3*a/4 ≤ Y.card) :
    a^2/4 ≤ (((Y ×ˢ Y).filter (distinct z)).card : ℝ) := by
  have row (x) : a/2 ≤ ((Y.filter (fun y => distinct z (x,y))).card : ℝ) := by
    have eq := card_filter_add_card_filter_not (s:=Y) (fun y => distinct z (x,y))
    have le := disallow Y z inj x
    have h : Y.card ≤ (Y.filter (fun y => distinct z (x,y))).card + 2 :=
      eq.ge.trans (Nat.add_le_add_left le _)
    have hx : (Y.card : ℝ) ≤ (Y.filter (fun y => distinct z (x,y))).card + (2:ℝ) :=
      by exact_mod_cast h
    linarith
  calc
    _ ≤ Y.card * (a/2) := by nlinarith
    _ = ∑ _x∈Y, a/2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x∈Y, ((Y.filter (fun y => distinct z (x,y))).card : ℝ) :=
      sum_le_sum fun x _ => row x
    _ = _ := by simp only [←sum_boole,sum_product]

theorem highSupport (s : Steps L w S 0) (pr : productBound S V)
    (hp : ∀ i∈L, 0 < s.h i)
    (p : Jet K) (q r c : A → Jet K) (Y : Finset A) (Q : I → Prop)
    (hd : 0 ≤ D)
    (P₀ : valued S V D p)
    (Q₀ : ∀ x∈Y, valued S V D (q x))
    (R₀ : ∀ x∈Y, valued S V D (r x))
    (C₀ : ∀ x∈Y, valued S V D (c x))
    (star : ∀ x∈Y, Spoke p (c x) ∧ Spoke (q x) (c x) ∧ Spoke (r x) (c x))
    (nz : ∀ x∈Y, denom (q x) (c x) (r x) (c x) ≠ 0)
    (inj : ∀ x∈Y, ∀ y∈Y, jump p (c x)=jump p (c y) → x=y)
    (n : ℕ) (hn : 0<n) (size : Y.card ≤ n)
    (δ : ℝ) (pos : 0 < δ) (big : 8 ≤ δ*n)
    (lots : ∀ i∈L, Q i → 3*(δ*n)/4 ≤ ((Y.filter (fun x =>
      light (stage s V i) (th s i) (q x) ∧ light (stage s V i) (th s i) (r x))).card : ℝ))
    (bad : ∀ i∈L, Q i → ¬light (stage s V i) (100*th s i) p) :
    mass L w Q ≤ 144000/δ^2 * D := by
  let good (i) (x) := light (stage s V i) (th s i) (q x) ∧ light (stage s V i) (th s i) (r x)
  let z (x : A) := jump p (c x)
  let bank := (Y ×ˢ Y).filter (distinct z)
  let test (i) (a : A × A) := good i a.1 ∧ good i a.2 ∧ Q i
  have sum : (δ*n)^2/4 * mass L w Q ≤ bank.card * (36000*D) := by
    apply weighted s.pos bank test Q
    · rintro ⟨x,y⟩ h
      obtain ⟨t,nxy⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp t
      have sep : denom p (c x) p (c y) ≠ 0 := sub_ne_zero.mpr nxy
      obtain ⟨a,b,d⟩ := star x hx
      obtain ⟨a',b',d'⟩ := star y hy
      refine (mass_mono s.pos ?_).trans
        (hotPair s pr hp P₀ (Q₀ x hx) (R₀ x hx) (C₀ x hx)
          (Q₀ y hy) (R₀ y hy) (C₀ y hy) (nz x hx) (nz y hy)
          sep a b d a' b' d')
      exact fun i hi h => ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,bad i hi h.2.2⟩
    intro i hi e
    have a := many (Y.filter (good i)) z (fun x hx y hy =>
      inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) big (lots i hi e)
    refine a.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro t ht
    obtain ⟨u,l⟩ := mem_filter.mp ht
    obtain ⟨x,y⟩ := mem_product.mp u
    obtain ⟨x,hx⟩ := mem_filter.mp x
    obtain ⟨y,hy⟩ := mem_filter.mp y
    have enter (P : A × A → Prop) (hP : P t) : t ∈ bank.filter P :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨x, y⟩, l⟩, hP⟩
    exact enter (test i) ⟨hx, hy, e⟩
  have less : bank.card ≤ n*n :=
    (card_le_card (filter_subset _ _)).trans ((card_product _ _).le.trans (Nat.mul_le_mul size size))
  have z' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show 0 < (δ*n)^2/4 by positivity)
  apply sum.trans
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less) (by positivity : (0:ℝ) ≤ 36000*D)).trans_eq ?_
  push_cast
  field_simp
  ring

end
end Erdos104C4.FourEdge
