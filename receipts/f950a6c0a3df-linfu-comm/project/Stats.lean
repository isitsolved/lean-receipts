import Extract
namespace LF
def cleanB (a b : Nat) : W → Bool
 | [] => true
 | c::s => decide (c<a → hi s ≤ b) && cleanB a b s
def avoid : W → Bool
 | [] => true
 | [_] => true
 | a::b::s => (!(a < b) || cleanB a b s) && avoid (b::s)
def u (cap : Nat) : W → Nat
 | [] => cap
 | [_] => cap
 | a::b::s => if a<b then min (b-1) (u cap (b::s)) else u cap (b::s)
def missing (cap : Nat) : W → Nat
 | [] => cap
 | a::w => min (a-1) (missing cap w)
def mex (s w : W) := missing (hi s) (absent s w)
def perms (s : W) := (pool s).filter avoid

theorem clean_iff (a b : Nat) (w : W) : cleanB a b w ↔ clean a b w := by
  induction w <;> simp [cleanB,clean, *] <;> grind
theorem legal_iff (c cap : Nat) (h : c ≤ cap) (w : W) :
    legal c w ↔ avoid w ∧ c ≤ u cap w := by
  induction w with
  | nil => simp [legal,avoid,u,h]
  | cons a w ih =>
    cases w with
    | nil => simp [legal,avoid,u,h]
    | cons b w =>
      simp only [legal,avoid,u,ih,Bool.and_eq_true,Bool.or_eq_true,clean_iff]
      grind
theorem avoid_iff (w : W) : avoid w ↔ legal 0 w := by
  simp [legal_iff 0 0 (Nat.le_refl _) w]
theorem missing_iff (cap c : Nat) (w : W) :
    c ≤ missing cap w ↔ c ≤ cap ∧ ∀ i ∈ w, c ≤ i-1 := by
  induction w with
  | nil => simp [missing]
  | cons i w ih => simp [missing,Nat.le_min,ih]; grind
theorem mex_iff {s : W} (ps : pos s) (c : Nat) (w : W) :
    c ≤ mex s w ↔ c ≤ hi s ∧ filled c s w := by
  simp [mex,missing_iff,absent,filled]
  unfold pos small at ps; grind
theorem u_le (cap : Nat) (w : W) : u cap w ≤ cap := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    cases w with
    | nil => exact Nat.le_refl _
    | cons b w => rw [u]; split <;> omega
theorem mex_le (s w : W) : mex s w ≤ hi s :=
  ((missing_iff (hi s) (mex s w) (absent s w)).mp (Nat.le_refl _)).1

structure Four where
  k : Nat
  x : Nat
  z : Nat
  t : Nat
  deriving DecidableEq, Repr
structure Six where
  a : Four
  u : Nat
  h : Nat
  deriving DecidableEq, Repr

abbrev score := W → Six
def P (s : W) : score := fun w =>
  ⟨⟨rmin w,lmin w,rmax 0 w,asc w⟩,u (hi s) w,w.headD 0⟩
def I (s : W) : score := fun w =>
  ⟨⟨w.count (s.headD 0),(hits s w).length,rmin w,(absent s w).length⟩,mex s w,hi (hits s w)⟩

def val (x z t : Rat) (c k : Nat) (f : Mark) (p : Six) :=
  (if c ≤ p.u then f p.h * x^p.a.x * z^p.a.z * t^(p.a.t+1) else 0) * flag k p.a.k
def jointAt (l r : List W) (p q : score) :=
  ∀ (x z t : Rat), z ≠ 0 → ∀ (c k : Nat) (f : Mark),
    total l (fun w => val x z t c k f (p w)) = total r (fun w => val x z t c k f (q w))

theorem total_filter (l : List W) (g : W → Bool) (f : W → Rat) :
    total (l.filter g) f = total l (fun a => if g a then f a else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [h,ih,Rat.zero_add]

open Classical
noncomputable section
theorem concrete {m : Nat} {s : W} (hs : good (m::s)) (pm : 0<m) :
    jointAt (perms (m::s)) (ipool (m::s)) (P (m::s)) (I (m::s)) := by
  intro x z t nz c k f
  let v : Params := ⟨t,z,nz,x,c⟩
  have ps : pos (m::s) := fun i h => Nat.lt_of_lt_of_le pm
    (low (List.pairwise_cons.mp hs).1 _ h)
  cases k
  ·
    have a (w : W) (h : w ∈ perms (m::s)) : val x z t c 0 f (P (m::s) w) = 0 := by
      have l := ((pool_mem hs).mp (List.mem_filter.mp h).1).length_eq
      have h := rmin_pos (s:=w) (by intro e; simp [e] at l)
      simp [val,P,flag,show 0≠rmin w by omega,Rat.mul_zero]
    have b (w : W) (h : w ∈ ipool (m::s)) : val x z t c 0 f (I (m::s) w) = 0 := by
      obtain ⟨w,rfl⟩ := inv_head (List.pairwise_cons.mp hs).1 (((ipool_ok hs).2 _).mp h)
      simp [val,I,flag,Rat.mul_zero]
    exact (total_congr a).trans (by rw [total_congr b,total_zero,total_zero])
  rename_i k
  by_cases hc : c ≤ hi (m::s)
  · have eq : (pt v (m::s)).q f k = (it v m s).q f k := by rw [joint v hs pm]
    rw [perms,total_filter]
    refine Eq.trans (b := (pt v (m::s)).q f k) ?_ ?_
    · apply total_congr
      intro w hw
      have h := ((pool_mem hs).mp hw).length_eq
      have ne : w ≠ [] := by intro e; simp [e] at h
      have frontw : front f w = f (w.headD 0) := by cases w; contradiction; rfl
      simp only [P,val,wt,v,legal_iff _ _ hc,frontw,flag]; grind
    rw [eq]
    apply total_congr
    intro w hw
    have hu := ((ipool_ok hs).2 _).mp hw
    obtain ⟨w,rfl⟩ := inv_head (List.pairwise_cons.mp hs).1 hu
    simp only [I,val,iw,v,mex_iff ps,hc,true_and,List.headD_cons,flag,List.count_cons_self]
  · have a (w : W) : val x z t c (k+1) f (P (m::s) w) = 0 := by
      simp [val,P,if_neg (fun h => hc (Nat.le_trans h (u_le _ w))),Rat.zero_mul]
    have b (w : W) : val x z t c (k+1) f (I (m::s) w) = 0 := by
      simp [val,I,if_neg (fun h => hc (Nat.le_trans h (mex_le _ w))),Rat.zero_mul]
    simp only [a,b,total_zero]
end
end LF
