import Pattern
import Growth
namespace LF
open Classical
noncomputable section

def front (f : Mark) : W → Rat
  | [] => 0
  | a::_ => f a

def firstGt (c : Nat) : Mark := fun i => if c < i then 1 else 0
def wt (t z x : Rat) (f : Mark) (g d : Nat) (w : W) : Rat :=
  if legal g w then front f w * x ^ lmin w * z ^ rmax d w * t ^ (asc w + 1)
  else 0

def sumW (t z x : Rat) (f : Mark) (g d : Nat) (r : Nat → Rat) : Ser :=
  fun s => total (pool s) (fun w => wt t z x f g d w * r (rmin w))
def whole (t z x : Rat) (f : Mark) (g d : Nat) : Ser :=
  sumW t z x f g d (fun _ => 1)

theorem power_add (x : Rat) (n k : Nat) : x ^ (n+k) = x^n * x^k := by
  induction k with
  | zero => simp [Rat.mul_one]
  | succ k ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]
theorem one_pow (k : Nat) : (1:Rat)^k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Rat.pow_succ,ih,Rat.mul_one]

variable (t z x : Rat) (f : Mark) (g d : Nat)
@[simp] theorem wt_nil : wt t z x f g d [] = 0 := by
  simp [wt,front,Rat.zero_mul]
@[simp] theorem sum_nil (r : Nat → Rat) : sumW t z x f g d r [] = 0 := by
  simp [sumW,pool,gen,Rat.zero_mul,Rat.add_zero]

theorem wcut {l r : W} {m : Nat} (a : small m l) (b : small m r)
    (dis : ∀ i ∈ l, i ∉ r) :
    wt t z x f g d (l++m::r) =
    x * ((wt t z x f (max g (hi r)) (max d (hi r)) l + f m * t * unit l) *
         (wt t z 1 (firstGt g) g d r + weight d m z * unit r)) := by
  unfold wt
  rw [legal_cut g a b dis,lmin_cut a b,rmax_cut d a,asc_cut a b]
  have step : (if max d (hi r) < m then 1 else 0) =
      (if r=[] then (if d<m then 1 else 0) else 0) := by
    by_cases e : r = []
    · simp [e,hi]
    · have h := b.lt e
      rw [if_neg e,if_neg (by omega)]
  rw [step,one_pow]
  cases l <;> cases r <;>
    simp only [List.nil_append,List.cons_append,front,firstGt,above,unit,
        hi,legal,List.cons_ne_nil,if_false,if_true,true_and,and_true,asc,lmin,
        List.reverse_nil,rmin,rmax,weight,Nat.max_zero, Nat.zero_add,Nat.add_zero,
        power_add,Rat.pow_zero,Rat.pow_succ,Rat.one_mul] <;>
    (repeat' split) <;> try contradiction
  all_goals grind only

theorem frozen {m : Nat} {s : W} (a : small m s) :
    legal (max g m) s ↔ legal g s := by
  induction s with
  | nil => simp [legal]
  | cons i l ih =>
    simp only [small,List.forall_mem_cons] at a
    cases l with
    | nil => simp [legal]
    | cons j l =>
      have t := a.2 j (by simp)
      rw [legal]
      conv => rhs; rw [legal]
      simp only [ih a.2,Nat.max_lt,t,and_true]

theorem fixed_max {m : Nat} {s : W} (a : small m s) :
    rmax (max d m) s = rmax d s := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    simp only [small,List.forall_mem_cons] at a
    rw [rmax,ih a.2,rmax]
    split <;> split <;> omega

theorem pool_unit (s : W) : total (pool s) unit = unit s := by
  cases s with
  | nil => simp [pool,gen,unit,Rat.add_zero]
  | cons m s =>
    have e (k : Nat) (a : W) (b : W) : unit (a ++ k::b) = 0 := by cases a <;> rfl
    simp [pool,gen,total_flat,cross,total_map,e,show unit (m::s) = 0 from rfl]

theorem sum_cut {s : W} {m : Nat} (hs : good s) (hm : small m s) (r : Nat → Rat) :
    sumW t z x f g d r (m::s) = x *
    part s (fun a b =>
      (whole t z x f (max g (hi b)) (max d (hi b)) a + f m * t * unit a) *
      (sumW t z 1 (firstGt g) g d (fun i => r (i+1)) b + (weight d m z * r 1) * unit b)) := by
  unfold whole sumW
  rw [pool_cut hs,← part_mul]
  apply part_congr
  intro a b h
  let F (i : W) := wt t z x f (max g (hi b)) (max d (hi b)) i + f m * t * unit i
  let G (j : W) := wt t z 1 (firstGt g) g d j * r (rmin j + 1) +
    weight d m z * r 1 * unit j
  refine Eq.trans (b:=total (pool a) (fun i => total (pool b) (fun j => x * (F i * G j)))) ?_ ?_
  · apply total_congr
    intro i hi'
    apply total_congr
    intro j hj
    have pi := (pool_mem (hs.sub h.sub.1)).mp hi'
    have pj := (pool_mem (hs.sub h.sub.2)).mp hj
    have li : small m i := fun _ q => (hm.sub h.sub.1) _ (pi.subset q)
    have lj : small m j := fun _ q => (hm.sub h.sub.2) _ (pj.subset q)
    have dis : ∀ v ∈ i, v ∉ j := by
      intro v q t
      exact (List.nodup_append.mp (h.perm.nodup_iff.mpr hs.nd)).2.2
        _ (pi.subset q) _ (pj.subset t) rfl
    rw [wcut t z x f g d li lj dis,rmin_cut li lj,hi_perm pj]
    unfold F G
    have eq : unit j * r (rmin j + 1) = unit j * r 1 := by
      cases j <;> simp [unit,rmin,Rat.zero_mul]
    grind only
  · rw [show (fun i => total (pool b) (fun j => x * (F i * G j))) =
        (fun i => x * (F i * total (pool b) G)) by
          funext i; rw [total_mul,total_mul]]
    rw [total_mul,total_mul']
    unfold F G
    simp only [total_add,total_mul (pool a) (f m * t) unit,
      total_mul (pool b) (weight d m z * r 1) unit,pool_unit,Rat.mul_one]
end
end LF
