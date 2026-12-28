import Thresholds
import DoubledPrice

/-! Summing individual edge bills and exchanging the finite sums over
edges and threshold cuts. A missing degree can be charged twice. -/

noncomputable section
namespace Prizmic.Small.Instance

variable (G : Instance)

def price (i : ℕ) := fee G.s.R i (G.mult i)

def base (i : ℕ) := 2000*G.s.R^2/(16*i^2+16*i+5)

theorem price_bound {a i : ℕ} (h : a ≤ i) : G.price i ≤ 2*G.base a := by
  have hd : 16*a^2+16*a+5 ≤ 16*i^2+16*i+5 := by
    have := Nat.pow_le_pow_left h 2
    omega
  exact Nat.mul_le_mul (by split <;> omega : (if G.mult i=0 then 2 else 1) ≤ 2)
    (Nat.div_le_div_left hd (by omega))

def crossed (i a b : ℕ) := (a ≤ i ∧ i < b) ∨ (b ≤ i ∧ i < a)
instance (i a b : ℕ) : Decidable (crossed i a b) := by unfold crossed; infer_instance

def pay (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pay a b i + if crossed i a b then G.price i else 0

def spent : ℕ → ℕ
  | 0 => 0
  | i+1 => spent i + G.price i * G.cut (i+1)

theorem pay_symm (a b j : ℕ) : G.pay a b j = G.pay b a j := by
  induction j with
  | zero => rfl
  | succ i ih => simp only [pay,ih,crossed]; split_ifs <;> omega

theorem pay_nat {a b : ℕ} (ha : 0 < G.mult a) (hab : a ≤ b) (j : ℕ) :
    G.pay a b j ≤ (2*(min j b-a)-1)*G.base a := by
  induction j with
  | zero => simp [pay]
  | succ i ih =>
    rw [pay]
    split
    · next h =>
      unfold crossed at h
      rw [min_eq_left (by omega : i+1 ≤ b)]
      rw [min_eq_left (by omega : i ≤ b)] at ih
      by_cases he : i=a
      · subst i
        have hp : G.price a = G.base a := by simp [price,fee,ha.ne',base]
        rw [hp]
        simp at ih ⊢
        exact ih
      · have h₁ : 2*(i+1-a)-1=(2*(i-a)-1)+2 := by omega
        rw [h₁,Nat.add_mul]
        exact Nat.add_le_add ih (G.price_bound (by omega))
    · rw [Nat.add_zero]
      exact ih.trans (Nat.mul_le_mul_right (G.base a) (by omega : 2*(min i b-a)-1 ≤ 2*(min (i+1) b-a)-1))

theorem ends_cost {p : Edge} (hp : p ∈ ends G.E) :
    cost G.s.R p.1 p.2 ≤ 1 := by
  have hl : cost G.s.R p.1 p.2 ≤ totalCost G.s.R (ends G.E) := by
    have hpos : ∀ q ∈ ends G.E, 0 ≤ cost G.s.R q.1 q.2 :=
      fun _ h => cost_nonneg _ (ends_positive h).1 (ends_positive h).2
    generalize ends G.E = es at hp hpos ⊢
    induction es with
    | nil => simp at hp
    | cons q es ih =>
      have hq := hpos q (by simp)
      have htail : ∀ x ∈ es, 0 ≤ cost G.s.R x.1 x.2 := fun x h => hpos x (by simp [h])
      rw [totalCost,List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hp with rfl|h
      · apply le_add_of_nonneg_right
        apply List.sum_nonneg
        intro u hu
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
        exact htail x hx
      · exact le_add_of_nonneg_of_le hq (ih h htail)
  have hc : (G.s.cap:ℝ) ≤ 1000 := by unfold Spec.cap; split <;> norm_num
  linarith only [G.budget,hl,hc]

theorem pay_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : 0 < G.mult a) (h₂ : 0 < G.mult b)
    (hc : cost G.s.R a b ≤ 1) (j : ℕ) :
    (G.pay a b j : ℝ) ≤ 1000 * cost G.s.R a b := by
  wlog h : a ≤ b generalizing a b
  · rw [G.pay_symm,cost_symm]
    exact this hb ha h₂ h₁ (by rwa [cost_symm]) (by omega)
  have hn := G.pay_nat h₁ h j
  rcases h.eq_or_lt with h|h
  · subst b
    have he : 2*(min j a-a)-1=0 := by omega
    rw [he,Nat.zero_mul] at hn
    rw [show G.pay a a j = 0 by omega,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (cost_nonneg _ ha hb)
  have ht := hn.trans (Nat.mul_le_mul_right _ (show 2*(min j b-a)-1 ≤ 2*(b-a)-1 by omega))
  have ht' : (G.pay a b j:ℝ) ≤ ((2*(b-a)-1:ℕ):ℝ) * (G.base a:ℝ) := by exact_mod_cast ht
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(b-a)),Nat.cast_mul,Nat.cast_sub h.le] at ht'
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at ht'
  have hpos : (0:ℝ) ≤ 2*((b:ℝ)-a)-1 := by
    have : (a:ℝ)+1 ≤ b := by exact_mod_cast (by omega : a+1 ≤ b)
    linarith only [this]
  have hf : (G.base a:ℝ) ≤ 1000 * stepCost G.s.R a := basic_fee G.s.R a
  linarith only [ht',mul_le_mul_of_nonneg_left hf hpos,doubled_price G.rpos ha h hc]

theorem bill_identity (j : ℕ) :
    G.spent j = ((ends G.E).map fun p => G.pay p.1 p.2 j).sum := by
  induction j with
  | zero => simp [pay,spent]
  | succ i ih =>
    rw [spent,ih]
    have hh : ∀ es : Edges, (∀ p ∈ es, p.1 < p.2 ∧ p.2 < G.s.n) →
        (es.map fun p => G.pay (degree G.E p.1) (degree G.E p.2) i).sum +
          G.price i * boundary (G.part (i+1)) es =
        (es.map fun p => G.pay (degree G.E p.1) (degree G.E p.2) (i+1)).sum := by
      intro es
      induction es with
      | nil => simp [boundary]
      | cons p es ih =>
        intro h
        obtain ⟨x,y⟩ := p
        obtain ⟨hxy,hy⟩ : x < y ∧ y < G.s.n := h (x,y) (by simp)
        have hx := Nat.lt_trans hxy hy
        specialize ih (fun _ hm => h _ (by simp [hm]))
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,boundary,Nat.mul_add]
        simp only [G.part_mem hx,G.part_mem hy,pay,crossed] at ih ⊢
        split_ifs <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
    simp only [ends,List.map_map,Function.comp_def,cut]
    exact hh G.E G.valid.2.2.1

theorem spent_bound (j : ℕ) : G.spent j ≤ G.s.cap := by
  have hl : ∀ p ∈ ends G.E, (G.pay p.1 p.2 j:ℝ) ≤ 1000 * cost G.s.R p.1 p.2 := by
    intro p hp
    have hc := G.ends_cost hp
    obtain ⟨h₁,h₂⟩ := ends_positive hp
    obtain ⟨⟨x,y⟩,he,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx,hy⟩ := G.valid.2.2.1 _ he
    exact G.pay_bound h₁ h₂ (G.mult_pos (Nat.lt_trans hx hy)) (G.mult_pos hy) hc j
  suffices (G.spent j:ℝ) ≤ (G.s.cap:ℝ) by exact_mod_cast this
  refine le_trans ?_ G.budget
  rw [G.bill_identity]
  generalize ends G.E = es at hl ⊢
  induction es with
  | nil => simp [totalCost]
  | cons p es ih =>
    specialize ih (fun q hq => hl q (by simp [hq]))
    simp only [totalCost,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    linarith only [ih,hl p (by simp)]

end Prizmic.Small.Instance
end

#print axioms Prizmic.Small.Instance.spent_bound

