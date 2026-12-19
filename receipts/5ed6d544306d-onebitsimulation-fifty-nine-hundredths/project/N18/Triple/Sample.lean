import N18.Triple.Levels

/-! # Exactness of sampling a linear density segment -/
namespace N18.Triple
open Quadrature
noncomputable section
set_option maxHeartbeats 900000

def multiplier (x y : Node) : ℕ := 210000000000000000 / (y.z-x.z)

def divisible (x : Node) : List Node → Bool
  | [] => true
  | y::ys => (multiplier x y * (y.z-x.z) == 210000000000000000) && divisible y ys

theorem law_divisible : divisible law.first law.rest = true := by decide +kernel

theorem coefficient {x y : Node} {a b : ℕ} (h : x.loc < y.loc) (hab : a ≤ b)
    (hk : multiplier x y * (y.z-x.z) = 210000000000000000) :
    ((↑(multiplier x y * (b-a):ℕ)):ℝ) * ((dim:ℝ)*ordinates) =
      unit * ((val b-val a)/(y.loc-x.loc)) := by
  have hxy : x.z < y.z := val_lt.mp h
  have hk' : (multiplier x y:ℝ)*((y.z:ℝ)-x.z) = 210000000000000000 := by
    rw [← Nat.cast_sub hxy.le,← Nat.cast_mul,hk]
    norm_num
  rw [← mul_div_assoc,eq_div_iff (sub_pos.mpr h).ne',Nat.cast_mul,Nat.cast_sub hab]
  norm_num [Node.loc,val,Exact.read,dim,ordinates,unit]
  linear_combination (100000000000*((b:ℝ)-a))*hk'

def partOf (k : Bool) (p : Point) := if k then p.1 else p.2

def term (k : Bool) (v b : Vec) (x : Node) :=
  (partOf k (amount v b x):ℝ) / ((dim:ℝ)*ordinates)

theorem blend_eq (k : Bool) (v b : Vec) {x y : Node} {z : ℕ}
    (h : x.loc < y.loc) (hx : x.z ≤ z) (hy : z ≤ y.z)
    (hk : multiplier x y * (y.z-x.z) = 210000000000000000) :
    (partOf k (blend v b z x y):ℝ) = unit * segmentValue (term k v b) x y (val z) := by
  have eq : partOf k (blend v b z x y) =
      multiplier x y*(y.z-z)*partOf k (amount v b x) +
      multiplier x y*(z-x.z)*partOf k (amount v b y) := by cases k <;> rfl
  have hc : (dim:ℝ)*ordinates ≠ 0 := by norm_num [dim,ordinates]
  have e (n : Node) : (partOf k (amount v b n):ℝ) =
      ((dim:ℝ)*ordinates)*term k v b n := by
    rw [term,mul_div_cancel₀ _ hc]
  rw [eq,Nat.cast_add,Nat.cast_mul (multiplier x y * (y.z-z)),
    Nat.cast_mul (multiplier x y * (z-x.z)),e x,e y,← mul_assoc _ _ (term k v b x),
    ← mul_assoc _ _ (term k v b y),
    coefficient h hy hk,coefficient h hx hk,segmentValue,Node.loc,Node.loc]
  ring

theorem sample_eq (k : Bool) (v b : Vec) {x : Node} {s : List Node} {z : ℕ}
    (h : ordered x s = true) (hd : divisible x s = true) (hne : s ≠ [])
    (hx : x.z ≤ z) (hz : z ≤ dim) :
    (partOf k (sample v b z x s):ℝ) = unit*profile (term k v b) x s (val z) := by
  induction s generalizing x with
  | nil => contradiction
  | cons y s ih =>
    have ht := order_cons h
    simp only [divisible,Bool.and_eq_true,beq_iff_eq] at hd
    rw [sample,profile]
    rcases le_or_gt z y.z with hy|hy
    · rw [Nat.ble_eq_true_of_le hy,if_pos (show val z ≤ y.loc from val_le.mpr hy)]
      exact blend_eq k v b ht.1 hx hy hd.1
    · have hn : Nat.ble z y.z = false := by simp [← Bool.not_eq_true,Nat.ble_eq,hy.not_ge]
      have hne' : s ≠ [] := by
        intro e
        have h' : y.z = dim := by simpa [e,ordered] using ht.2
        omega
      rw [hn,if_neg (not_le.mpr (show y.loc < val z from val_lt.mpr hy))]
      exact ih ht.2 hd.2 hne' hy.le

theorem amount_eq (k : Bool) (v b : Vec) (x : Node) :
    term k v b x = if k then
        scaled v ⬝ᵥ ordin x.north + scaled b ⬝ᵥ ordin x.q
      else scaled v ⬝ᵥ ordin x.south := by
  cases k
  · exact (cross_ordinates v x.south).symm
  · change (↑(cross v x.north + cross b x.q):ℝ)/_ = _ + _
    rw [Nat.cast_add,add_div,cross_ordinates,cross_ordinates]

theorem sample_means (v b : Vec) {z : ℕ} (hz : z ≤ dim) :
    let vals := sample v b z law.first law.rest
    (vals.1:ℝ) = unit*(scaled v ⬝ᵥ ordinateAt Node.north (val z) +
      scaled b ⬝ᵥ ordinateAt Node.q (val z)) ∧
    (vals.2:ℝ) = unit*(scaled v ⬝ᵥ ordinateAt Node.south (val z)) := by
  obtain ⟨x,_,y,_,u,w,_,_,_,_,hf⟩ :=
    neighboring law_valid.2 ((Law.start law_valid).le.trans (val_pos z))
      ((val_le.mpr hz).trans_eq val_dim)
  have eq (k) := sample_eq k v b law_valid.2 law_divisible (by decide)
    (by rw [law_valid.1]; omega) hz
  change (partOf true (sample v b z law.first law.rest):ℝ) = _ ∧
    (partOf false (sample v b z law.first law.rest):ℝ) = _
  have hm (f) : ordinateAt f (val z) = u • ordin (f x) + w • ordin (f y) :=
    funext (fun i => hf (fun p => ordin (f p) i))
  rw [eq,eq,hf,hf]
  simp only [hm,amount_eq,if_true,Bool.false_eq_true,if_false,dotProduct_add,dotProduct_smul,
    smul_eq_mul]
  exact ⟨by ring,trivial⟩

#print axioms sample_means
end
end N18.Triple


