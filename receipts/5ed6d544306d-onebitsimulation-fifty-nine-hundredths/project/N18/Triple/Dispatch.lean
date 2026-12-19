import N18.Triple.Raw
import N18.Coupled.Angular

/-!
# Correctness of the short lookup table

A table entry is either a direction to the full search tree or a
piecewise linear upper bound with at most one corner. Checking the
endpoints of these linear pieces suffices by convexity. No assumption
on the encoding used to generate the compressed words is needed.
-/
namespace N18.Triple
noncomputable section

def Tree.full : Tree → Coupled.Tree
  | .leaf s k => .leaf s k
  | .split y a b => .split y a.full b.full

theorem Tree.run_eq (t : Tree) (B V : ℕ) : t.run B V = t.full.query B V := by
  induction t with
  | leaf => rfl
  | split y a b ha hb =>
    change (bif Nat.ble (B*y) V then a.run B V else b.run B V) = _
    simp only [ha,hb,full,Coupled.Tree.query,Bool.cond_eq_ite,Nat.ble_eq]
    split_ifs <;> first | rfl | omega

def Tree.Valid (t : Tree) := t.full.ok 0 0 0 dim = true

theorem Tree.cost {t : Tree} (h : t.Valid) (B V : ℕ) :
    t.run B V = Coupled.Tree.pay B V t.full.nodes := by
  rw [run_eq,Coupled.Tree.query_eq h (by simp)]
  simp

theorem pay_scale (xs : List ℕ) (p B V : ℕ) :
    Coupled.Tree.pay (p*B) (p*V) xs = p * Coupled.Tree.pay B V xs := by
  induction xs with
  | nil => simp [Coupled.Tree.pay]
  | cons x xs ih =>
    simp only [Coupled.Tree.pay,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.mul_add,Nat.mul_sub,Nat.mul_assoc]

theorem pay_sum (xs : List ℕ) (B V B' V' : ℕ) :
    Coupled.Tree.pay (B+B') (V+V') xs ≤ Coupled.Tree.pay B V xs + Coupled.Tree.pay B' V' xs := by
  induction xs with
  | nil => simp [Coupled.Tree.pay]
  | cons x xs ih =>
    simp only [Coupled.Tree.pay,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    omega

/-- Integer form of the chord inequality for the sum of positive parts. -/
theorem Tree.chord {t : Tree} (ht : t.Valid) {l r m s B V : ℕ}
    (hl : t.run 1 l + l*m ≤ s) (hr : t.run 1 r + r*m ≤ s)
    (hlr : l < r) (hp : B*l ≤ V) (hq : V ≤ B*r) :
    t.run B V + V*m ≤ B*s := by
  rw [t.cost ht] at hl hr ⊢
  let a := B*r-V
  let b := V-B*l
  have h₁ : a+b = (r-l)*B := by
    rw [Nat.sub_mul,mul_comm r,mul_comm l]
    unfold a b
    omega
  have h₂ : a*l+b*r = (r-l)*V := by
    unfold a b
    rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,show B*r*l=B*l*r by ring,
      mul_comm r V,mul_comm l V]
    have hx := Nat.mul_le_mul_right l hq
    have hy := Nat.mul_le_mul_right r hp
    rw [show B*r*l=B*l*r by ring] at hx
    omega
  have h := pay_sum t.full.nodes (a*1) (a*l) (b*1) (b*r)
  rw [pay_scale,pay_scale,mul_one,mul_one,h₁,h₂,pay_scale] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hlr)
  rw [Nat.mul_add,← Nat.mul_assoc _ V,← h₂,Nat.add_mul,← Nat.mul_assoc,← h₁,Nat.add_mul]
  have hs := add_le_add (Nat.mul_le_mul_left a hl) (Nat.mul_le_mul_left b hr)
  simp only [Nat.mul_add,← Nat.mul_assoc] at hs
  omega

def linearCheck (t : Tree) (m s l r : ℕ) : Bool :=
  Nat.ble (t.run 1 l + l*m) s && Nat.ble (t.run 1 r + r*m) s

def wordCheck (t : Tree) (l r y m s : ℕ) : Bool :=
  bif Nat.ble y dim then
    bif y == 0 then linearCheck t m s l r
    else decide (l < y ∧ y < r) && linearCheck t (m+1) (s+y) l y && linearCheck t m s y r
  else true

theorem linear_sound {t : Tree} (ht : t.Valid) {m s l r B V : ℕ}
    (hw : linearCheck t m s l r = true)
    (hlr : l < r) (hp : B*l ≤ V) (hq : V ≤ B*r) :
    t.run B V + V*m ≤ B*s := by
  simp only [linearCheck,Bool.and_eq_true,Nat.ble_eq] at hw
  exact Tree.chord ht hw.1 hw.2 hlr hp hq

theorem word_sound {t : Tree} (ht : t.Valid) {y m s l r B V : ℕ}
    (hw : wordCheck t l r y m s = true) (hy : y ≤ dim)
    (hlr : l < r) (hp : B*l ≤ V) (hq : V ≤ B*r) :
    t.run B V ≤ (B*s-V*m)+(B*y-V) := by
  simp only [wordCheck,Bool.cond_eq_ite,Nat.ble_eq,hy,↓reduceIte,beq_iff_eq] at hw
  split at hw
  · have h := linear_sound ht hw hlr hp hq
    omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
    rcases le_total V (B*y) with h|h
    · have hn := linear_sound ht hw.1.2 hw.1.1.1 hp h
      rw [Nat.mul_succ,Nat.mul_add] at hn
      omega
    · have hn := linear_sound ht hw.2 hw.1.1.2 h hq
      omega

def Rule.bucket (g : Rule) (i : ℕ) :=
  let data := Nat.shiftRight g.code (88*i)
  let y := Nat.land data 1073741823
  let m := Nat.land (Nat.shiftRight data 30) 8191
  let s := Nat.land (Nat.shiftRight data 43) 35184372088831
  wordCheck g.tree (i*g.width) ((i+1)*g.width) y m s

def Rule.Table (g : Rule) (n : ℕ) :=
  g.tree.Valid ∧ 0 < g.width ∧ dim ≤ n*g.width ∧
  (List.range n).all g.bucket = true

theorem Rule.majorant {g : Rule} {n : ℕ} (h : g.Table n) (B V : ℕ) :
    g.tree.run B V ≤ g.query B V := by
  obtain ⟨ht,hw,hn,hb⟩ := h
  simp only [query,dispatch,Bool.cond_eq_ite,Nat.ble_eq]
  change _ ≤ if B*dim ≤ V then 0 else _
  split
  next h =>
    rw [Tree.cost ht,Coupled.Tree.inactive]
    intro z hz
    exact (Nat.mul_le_mul_left B (Coupled.Tree.ordered ht hz).2).trans h
  next h =>
    have hpos : 0 < B := by
      by_contra! he
      exact h (by simp [Nat.eq_zero_of_le_zero he])
    have hbw := Nat.mul_pos hw hpos
    let i := V/(g.width*B)
    have hi : i < n := by
      apply (Nat.div_lt_iff_lt_mul hbw).mpr
      rw [← Nat.mul_assoc,mul_comm _ B]
      exact lt_of_lt_of_le (lt_of_not_ge h) (Nat.mul_le_mul_left B hn)
    have h₁ : B*(i*g.width) ≤ V := by
      rw [mul_comm B, Nat.mul_assoc]
      exact Nat.div_mul_le_self _ _
    have h₂ : V ≤ B*((i+1)*g.width) := by
      rw [mul_comm B, Nat.mul_assoc, Nat.succ_mul]
      exact le_of_lt (Nat.lt_div_mul_add hbw)
    have h₃ : i*g.width < (i+1)*g.width := by rw [Nat.succ_mul]; omega
    have hw' := List.all_eq_true.mp hb i (List.mem_range.mpr hi)
    unfold bucket at hw'
    split
    next hy => exact word_sound ht hw' hy h₃ h₁ h₂
    next => exact le_rfl

#print axioms Rule.majorant
end
end N18.Triple

