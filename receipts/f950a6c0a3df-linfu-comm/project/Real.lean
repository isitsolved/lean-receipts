import Weights
namespace LF
open Classical
noncomputable section
structure Params where
  t : Rat
  z : Rat
  nz : z ≠ 0
  x : Rat
  c : Nat

def Params.cfg (v : Params) : Cfg := ⟨v.c,0,Nat.zero_le _⟩
variable (v : Params)
theorem whole_step (x : Rat) (f : Mark) (g d m : Nat) (s : W)
    (hs : good s) (hm : small m s) :
    whole v.t v.z x f g d (m::s) = x *
    part s (fun a b =>
      (whole v.t v.z x f (max g (hi b)) (max d (hi b)) a + f m * v.t * unit a) *
      (whole v.t v.z 1 (firstGt g) g d b + weight d m v.z * unit b)) := by
  unfold whole
  rw [sum_cut v.t v.z x f g d hs hm]
  simp only [whole,Rat.mul_one]

theorem whole_stable {s : W} {m : Nat} (hs : good s) (hm : small m s)
    (x : Rat) (f f' : Mark) (g d : Nat) (e : ∀ i ∈ s, f' i = f i) :
    whole v.t v.z x f' (max g m) (max d m) s = whole v.t v.z x f g d s := by
  apply total_congr
  intro w u
  have b := ((pool_mem hs).mp u).subset
  have a : small m w := fun i h => hm i (b h)
  have k : front f' w = front f w := by
    cases w with
    | nil => rfl
    | cons i l => exact e i (b List.mem_cons_self)
  simp only [wt,k,frozen g a,fixed_max d a]

def impl : Law where
  t := v.t
  z := v.z
  w := v.z⁻¹
  zw := Rat.mul_inv_cancel v.z v.nz
  B f := whole v.t v.z 1 (firstGt f)
  nil := by intros; simp [whole]
  stable := by
    intro f g d m x hs hm
    constructor
    · apply whole_stable v hs hm
      intro i h
      simp [firstGt,Nat.max_lt,hm i h]
    · apply whole_stable v hs hm; intros; rfl
  step := by
    intro f g d m s hs hm
    rw [whole_step v _ _ _ _ _ _ hs hm,Rat.one_mul]
    have e : firstGt f m * v.t = gate f m v.t := by
      unfold firstGt gate; split <;> grind
    rw [e]

def mainHead : Head (impl v) where
  x := v.x
  B := whole v.t v.z v.x
  nil := by intros; simp [whole]
  stable := by
    intro f g d m s hs hm
    apply whole_stable v hs hm; intros; rfl
  mark := by
    intro f g d m n s hs hn
    apply total_congr
    intro w u
    have e := ((pool_mem hs).mp u).subset
    have a : front (reset m n f) w = front f w := by
      cases w with
      | nil => rfl
      | cons i l =>
        have a := hn i (e List.mem_cons_self)
        simp [front,reset,show i ≠ n by omega]
    simp only [wt,a]
  step := whole_step v v.x

def flag (i j : Nat) : Rat := if i=j then 1 else 0
def R (k : Nat) (s : W) :=
  sumW v.t v.z 1 (firstGt v.c) v.c 0 (flag k) s + (v.z * flag k 0) * unit s

theorem rmin_pos {s : W} (h : s ≠ []) : 0 < rmin s := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [rmin]
    by_cases q : s = []
    · simp [q,rmin]
    · have := ih q; omega

theorem Rzero : R v 0 = fun x => v.z * unit x := by
  funext s
  have a : sumW v.t v.z 1 (firstGt v.c) v.c 0 (flag 0) s = 0 := by
    rw [sumW,← total_zero (pool s)]
    apply total_congr
    intro w _
    by_cases e : w = []
    · simp [e,Rat.zero_mul]
    · have := rmin_pos e
      rw [flag,if_neg (by omega),Rat.mul_zero]
  rw [R,a,flag,if_pos rfl,Rat.mul_one,Rat.zero_add]

theorem real_cut (x : Rat) (f : Mark) {m : Nat} {s : W} (hs : good s)
    (hm : small m s) (pm : 0 < m) (k : Nat) :
    sumW v.t v.z x f v.c 0 (flag (k+1)) (m::s) =
    x * part s (fun a b =>
      (whole v.t v.z x f (max v.c (hi b)) (max 0 (hi b)) a + f m * v.t * unit a) *
        R v k b) := by
  rw [sum_cut v.t v.z x f _ _ hs hm]
  have e : (fun i => flag (k+1) (i+1)) = flag k := by funext i; simp [flag]
  rw [e,weight,if_pos pm,show flag (k+1) 1 = flag k 0 by simp [flag]]
  rfl

def tails : Tail (impl v) v.cfg where
  R := R v
  zero := Rzero v
  nil := by intro k; simp [R,flag,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
  next := by
    intro m s hs hm pm k
    rw [R,real_cut v 1 _ hs hm pm,Rat.one_mul]
    have e : firstGt v.c m * v.t = gate v.c m v.t := by
      unfold firstGt gate; split <;> grind
    simp only [e,Rat.add_mul,part_add,show unit (m::s) = 0 from rfl,
      Rat.mul_zero,Rat.add_zero]
    have w : part s (fun a b => gate v.c m v.t * unit a * R v k b) =
        gate v.c m v.t * R v k s := by
      simp only [Rat.mul_assoc,part_mul,part_l]
    rw [w]
    rfl
end
end LF
