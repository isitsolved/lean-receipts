import N18.Triple.Frame
import N18.Triple.Start

/-! # Discrete tests at zero and between neighboring cut masses -/
namespace N18.Triple
open Quadrature Radial
noncomputable section

def zeroCheck (c : ℕ) (b : Vec) : Bool :=
  (law.first::law.rest).all (fun x => Nat.ble (cross b x.q) (200*c*x.z))

def straightCheck (l r : ℕ) : Bool :=
  decide (∀ o : Order,
    let x := coords weights (seq o 0)
    let y := coords weights (seq o 1)
    (r ≤ x ∨ x ≤ l) ∧ (r ≤ x+y ∨ x+y ≤ l))

def safeCheck (l r m n : ℕ) (b d : Vec) : Bool :=
  decide (∀ o : Order,
    cross d (token o r) + cross b (token o l) ≤
    cross d (token o l) + cross b (token o r) + (m+n)^2)

theorem zero_sound {c : ℕ} {b : Vec} (h : zeroCheck c b = true) :
    Starts (val c) (scaled b) := by
  intro x hx
  have hb := Nat.le_of_ble_eq_true (List.all_eq_true.mp h x hx)
  have hn : (cross b x.q:ℝ) ≤ 200*(c:ℝ)*x.z := by exact_mod_cast hb
  rw [cross_ordinates]
  norm_num [Node.loc,val,Exact.read,dim,ordinates]
  linarith only [hn]

theorem straight_sound {l r : ℕ} (h : straightCheck l r = true) :
    Straight (val l) (val r) := by
  intro o
  have ho := of_decide_eq_true h o
  simp only [Between,W,scaled,← val_add,val_le]
  exact ho

theorem safe_sound {l r m n : ℕ} {b d : Vec} (h : safeCheck l r m n b d = true) :
    Safe (val l) (val r) (scaled b) (scaled d) (val m) (val n) := by
  intro o
  have ho : (cross d (token o r):ℝ)+cross b (token o l) ≤
    (cross d (token o l):ℝ)+cross b (token o r)+((m:ℝ)+n)^2 := by
    exact_mod_cast of_decide_eq_true h o
  rw [← token_eq,← token_eq]
  simp only [sub_dotProduct,dotProduct_sub,dot_scaled]
  norm_num [val,Exact.read,dim]
  linarith only [ho]

variable {q : Band} {p a b : ℝ} {k j : Frame}

def Frame.initial (q : Band) (k : Frame) :=
  zeroCheck q.lo.c k.left && zeroCheck q.hi.c k.right &&
    decide (0 < k.a) && straightCheck 0 k.a

def Frame.follows (k j : Frame) :=
  decide (k.a < j.a) && straightCheck k.a j.a &&
    safeCheck k.a j.a k.m j.m k.left j.left && safeCheck k.a j.a k.m j.m k.right j.right

theorem starts_mix (hm : Mix q p a b) (h : k.initial q = true) :
    Starts (bias p) (k.slope a b) := by
  simp only [Frame.initial,Bool.and_eq_true] at h
  intro x hx
  rw [Frame.slope,hm.bias_eq,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (zero_sound h.1.1.1 x hx) hm.left,
    mul_le_mul_of_nonneg_left (zero_sound h.1.1.2 x hx) hm.right]

theorem follows_mix (hm : Mix q p a b) (h : k.follows j = true) :
    Safe (val k.a) (val j.a) (k.slope a b) (j.slope a b) (val k.m) (val j.m) := by
  simp only [Frame.follows,Bool.and_eq_true] at h
  intro o
  have h₁ := mul_le_mul_of_nonneg_left (safe_sound h.1.2 o) hm.left
  have h₂ := mul_le_mul_of_nonneg_left (safe_sound h.2 o) hm.right
  simp only [Frame.slope,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂,congrArg (· * (val k.m+val j.m)^2) hm.sum]

theorem beforeFirst (hm : Mix q p a b) (h : k.initial q = true)
    (hp : 1/2 < p) (hq : p < 1)
    {u : Direction} {v : R3} (hv : Box v) (hl : mass v ≤ val k.a)
    (hk : Pass p u (val k.a) (k.slope a b) (val k.m)) : Sufficient p u v := by
  have h' := starts_mix hm h
  simp only [Frame.initial,Bool.and_eq_true,decide_eq_true_eq] at h
  have hst := straight_sound h.2
  have hlt := val_lt.mpr h.1.2
  rw [val_zero] at hst hlt
  exact interpolate hv (mass_box hv).1 hl hlt hst
    (fun o => by rw [sub_self,zero_dotProduct]; exact sq_nonneg _)
    (zero_pass hp hq h' u) hk

#print axioms follows_mix
end
end N18.Triple
