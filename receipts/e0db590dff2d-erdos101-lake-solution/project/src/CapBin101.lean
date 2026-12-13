import CapHJGrid101
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod

namespace CapBin101
open Classical
noncomputable section

variable {p n : ℕ} [NeZero p] [NeZero n]
set_option maxHeartbeats 600000

def bin (n : ℕ) (x : ZMod p) : ZMod n := ↑(n * x.val / p)

theorem cast_wrap (n : ℕ) [NeZero n] (x y : ZMod p) :
    bin n (x+y) = ↑(n * (x.val + y.val) / p) := by
  unfold bin
  by_cases h : x.val + y.val < p
  · rw [ZMod.val_add_of_lt h]
  · have hk : x.val + y.val = (x+y).val + p := by
      rw [ZMod.val_add_of_le (not_lt.mp h), Nat.sub_add_cancel (not_lt.mp h)]
    rw [hk, Nat.mul_add, Nat.mul_comm n p, Nat.add_mul_div_left _ _ (NeZero.pos p),
      Nat.cast_add, ZMod.natCast_self, add_zero]

theorem carry (n : ℕ) [NeZero n] (x y : ZMod p) :
    ∃ t : Fin 2, bin n (x+y) = bin n x + bin n y + ↑t.val := by
  rw [cast_wrap, Nat.mul_add, Nat.add_div (NeZero.pos p), Nat.cast_add, Nat.cast_add]
  split
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

theorem bin_val (n : ℕ) [NeZero n] (x : ZMod p) :
    (bin n x).val = n * x.val / p :=
  ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos n)))

theorem bin_gap {x y : ZMod p} (h : bin n x = bin n y) :
    x.val - y.val ≤ p/n := by
  have he := congrArg ZMod.val h
  rw [bin_val,bin_val] at he
  rw [Nat.le_div_iff_mul_le (NeZero.pos n), Nat.mul_comm, Nat.mul_sub]
  have h1 := Nat.div_add_mod (n*x.val) p
  have h2 := Nat.div_add_mod (n*y.val) p
  rw [he] at h1
  have h3 := Nat.mod_lt (n*x.val) (NeZero.pos p)
  omega

theorem capacity (z : ZMod n) (S : Finset (ZMod p))
    (hS : ∀ x ∈ S, bin n x = z) : S.card ≤ p / n + 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image S ZMod.val h
  rw [← Finset.card_range (p / n + 1)]
  refine Finset.card_le_card_of_injOn (fun x : ZMod p => x.val - y.val) ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bin_gap ((hS x hx).trans (hS y hy).symm)))
  · intro x hx w hw he
    have a := hmin x hx
    have b := hmin w hw
    exact ZMod.val_injective p (by change x.val - y.val = w.val - y.val at he; omega)

variable {V E : Type}

def sealed (n : ℕ) (S : Finset V) (w : V → ZMod p) (k : ZMod p) (x : V) : Prop :=
  ∀ y ∈ S, ∀ i j : Fin 2, bin n (k*w x) - ↑i.val = bin n (k*w y) - ↑j.val → w x = w y

def defects (n : ℕ) (S : Finset V) (w : V → ZMod p) (x : V) : Finset (ZMod p) :=
  Finset.univ.filter (fun k => ¬sealed n S w k x)

def hits (n : ℕ) (d : ZMod p) (t : Fin 2 × Fin 2 × Fin 2) : Finset (ZMod p) :=
  Finset.univ.filter (fun k => d ≠ 0 ∧
    bin n (k*d) = (↑t.1.val : ZMod n) - ↑t.2.1.val - ↑t.2.2.val)

theorem hits_bound [Fact p.Prime] (d : ZMod p) (t : Fin 2 × Fin 2 × Fin 2) :
    (hits n d t).card ≤ p/n + 1 := by
  by_cases hd : d = 0
  · simp [hits,hd]
  let e := Equiv.mulRight₀ d hd
  rw [← Finset.card_image_of_injective _ e.injective]
  refine capacity (n:=n) (↑t.1.val - ↑t.2.1.val - ↑t.2.2.val) _ ?_
  intro z hz
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_filter.mp hk).2.2

theorem defects_bound [Fact p.Prime] (S : Finset V) (w : V → ZMod p) (x : V) :
    (defects n S w x).card ≤ S.card * (8*(p/n+1)) := by
  let bad := fun y => Finset.univ.biUnion (hits n (w x - w y))
  have bdy (y) : (bad y).card ≤ 8*(p/n+1) := by
    have h := Finset.card_biUnion_le_card_mul Finset.univ (hits n (w x - w y))
      (p/n+1) (fun t _ => hits_bound _ _)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_biUnion_le_card_mul S bad _ (fun y _ => bdy y))
  intro k hk
  have h := (Finset.mem_filter.mp hk).2
  unfold sealed at h
  push Not at h
  obtain ⟨y,hy,i,j,he,hne⟩ := h
  obtain ⟨u,hu⟩ := carry n (k * (w x - w y)) (k * w y)
  rw [mul_sub,sub_add_cancel] at hu
  refine Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_biUnion.mpr
    ⟨(i,j,u), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hne, ?_⟩⟩⟩
  change bin n (k * (w x - w y)) = (↑i.val : ZMod n) - ↑j.val - ↑u.val
  rw [hu] at he
  rw [mul_sub]
  linear_combination he

def live (n : ℕ) (S : Finset V) (w : V → ZMod p) (a b c : E → V) (k : ZMod p) (e : E) :=
  sealed n S w k (a e) ∧ sealed n S w k (b e) ∧ sealed n S w k (c e)

theorem survival [Fact p.Prime] (S : Finset V) (w : V → ZMod p)
    (a b c : E → V) (e : E) (hn : 128*S.card ≤ n) (hp : n ≤ p) :
    p ≤ 2 * (Finset.univ.filter (fun k => live n S w a b c k e)).card := by
  let U := defects n S w (a e)
  let V' := defects n S w (b e)
  let W := defects n S w (c e)
  let R := fun k => live n S w a b c k e
  have sub : Finset.univ.filter (fun k => ¬R k) ⊆ U ∪ V' ∪ W := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    simp only [U,V',W,defects,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold R live at h
    tauto
  have hu : (Finset.univ.filter (fun k => ¬R k)).card ≤ U.card + V'.card + W.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have ha : U.card ≤ S.card * (8*(p/n+1)) := defects_bound S w _
  have hb : V'.card ≤ S.card * (8*(p/n+1)) := defects_bound S w _
  have hc : W.card ≤ S.card * (8*(p/n+1)) := defects_bound S w _
  have hn' : 128 * (S.card * (p/n+1)) ≤ 2 * p := calc
    _ = (128 * S.card) * (p/n+1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ n * (p/n+1) := Nat.mul_le_mul_right _ hn
    _ ≤ 2 * p := by rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le p n; omega
  have hall : (Finset.univ.filter R).card + (Finset.univ.filter (fun k => ¬R k)).card = p := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have t : S.card * (8*(p/n+1)) = 8 * (S.card * (p/n+1)) := Nat.mul_left_comm _ _ _
  change p ≤ 2 * (Finset.univ.filter R).card
  omega

theorem select_many (L : Finset E) (R : ZMod p → E → Prop)
    (h : ∀ e ∈ L, p ≤ 2 * (Finset.univ.filter (fun k => R k e)).card) :
    ∃ k, L.card ≤ 2 * (L.filter (R k)).card := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => (L.filter (R k)).card) Finset.univ_nonempty
  refine ⟨k, Nat.le_of_mul_le_mul_right ?_ (NeZero.pos p)⟩
  calc
    L.card * p = ∑ _e ∈ L, p := by simp
    _ ≤ ∑ e ∈ L, 2 * (Finset.univ.filter (fun k => R k e)).card :=
      Finset.sum_le_sum h
    _ = ∑ j : ZMod p, 2 * (L.filter (R j)).card := by
      have he (s : Finset E) (R : E → Prop) :
          (s.filter R).card = ∑ e ∈ s, if R e then 1 else 0 := by simp
      have he' (R : ZMod p → Prop) :
          (Finset.univ.filter R).card = ∑ j, if R j then 1 else 0 := by simp
      simp only [he, he', Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j : ZMod p, 2 * (L.filter (R k)).card := by
      apply Finset.sum_le_sum
      exact fun j hj => Nat.mul_le_mul_left _ (hk j hj)
    _ = 2 * (L.filter (R k)).card * p := by
      rw [Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul,mul_comm]

theorem survive [Fact p.Prime] (S : Finset V) (L : Finset E)
    (w : V → ZMod p) (a b c : E → V) (hn : 128*S.card ≤ n) (hp : n ≤ p) :
    ∃ k : ZMod p, ∃ F : Finset E, F ⊆ L ∧ L.card ≤ 2 * F.card ∧
      ∀ e ∈ F, live n S w a b c k e := by
  obtain ⟨k,hk⟩ := select_many L (live n S w a b c) (fun e _ => survival S w a b c e hn hp)
  exact ⟨k,L.filter (live n S w a b c k), Finset.filter_subset _ _, hk,
    fun _ he => (Finset.mem_filter.mp he).2⟩

end
end CapBin101

