import Mathlib.Tactic

namespace Equalizing
abbrev State := ℕ × ℕ

/-- False increments the first coordinate and doubles the second. True does the reverse. -/
def run : List Bool → State → State
  | [], p => p
  | false::w, (x,y) => run w (x+1,2*y)
  | true::w, (x,y) => run w (2*x,y+1)

private theorem run_append (w v : List Bool) (p : State) : run (w++v) p = run v (run w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rcases p with ⟨x,y⟩;cases b <;> apply ih

private theorem left_run (i x y : ℕ) : run (List.replicate i false) (x,y)=(x+i,2^i*y) := by
  induction i generalizing x y with
  | zero => simp [run]
  | succ i ih => rw [List.replicate_succ,run,ih,pow_succ];congr 1 <;> ring

private theorem lower_count (w : List Bool) (x y : ℕ) : 2^(w.count true)*x ≤ (run w (x,y)).1 := by
  induction w generalizing x y with
  | nil => simp [run]
  | cons b w ih =>
    cases b
    · simpa [run] using (show 2^w.count true*x≤_ from (Nat.mul_le_mul_left _ (Nat.le_succ x)).trans (ih (x+1) (2*y)))
    · simp [run,pow_succ,Nat.mul_assoc] at *
      exact ih _ _

private def singleR (i c : ℕ) : List Bool := List.replicate i false ++ true::List.replicate c false

private theorem classify (w : List Bool) :
    w=List.replicate w.length false ∨ (∃ i c, w=singleR i c) ∨ 2≤w.count true := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    cases b
    · rcases ih with e|⟨i,c,e⟩|h
      · left;simpa [List.replicate_succ] using congrArg (false::·) e
      · right;left;exact ⟨i+1,c,by rw [e];simp [singleR,List.replicate_succ]⟩
      · exact Or.inr (Or.inr (by simpa using h))
    · rcases ih with e|⟨i,c,e⟩|h
      · exact Or.inr (Or.inl ⟨0,w.length,by simpa [singleR] using congrArg (true::·) e⟩)
      · right;right;rw [e];simp [singleR,List.count_append];omega
      · right;right;simp only [List.count_cons_self];omega

private theorem single_run (n i c : ℕ) : run (singleR i c) (n,0)=(2*(n+i)+c,2^c) := by
  rw [singleR,run_append,left_run]
  simp [run,left_run]

/-- t starts at zero here. The number of final left moves is a positive multiple of four. -/
def block (t : ℕ) := 4*t+4
def scale (t : ℕ) := 4*16^t
def start (t : ℕ) := 5*scale t-t-2
def shortWord (t : ℕ) := [true,false,false,true] ++ List.replicate (block t) false
def longWord (t : ℕ) := singleR (3*scale t-(t+1)) (block t+2)

private theorem scale_lower (t : ℕ) : 4*(t+1) ≤ scale t := by
  induction t with
  | zero => decide
  | succ t ih => simp only [scale,pow_succ] at *;omega
private theorem pow_block (t : ℕ) : 2^(block t)=4*scale t := by
  simp [block,scale,pow_add,pow_mul];ring

theorem short_route (t : ℕ) : (shortWord t).length=block t+4 ∧
    run (shortWord t) (start t,0)=(20*scale t,20*scale t) := by
  constructor
  · simp [shortWord]
  · rw [shortWord,run_append]
    simp only [run,left_run,pow_block]
    have := scale_lower t
    unfold start block
    congr 1 <;> omega

theorem long_route (t : ℕ) :
    run (longWord t) (start t,0)=(16*scale t,16*scale t) := by
  rw [longWord,single_run,pow_add,pow_block]
  have := scale_lower t
  unfold start block
  norm_num
  congr 1 <;> omega

theorem short_lower (t m : ℕ) (w : List Bool) (len : w.length ≤ block t+4)
    (diag : run w (start t,0) = (m,m)) : 4*start t ≤ m := by
  have hk := scale_lower t
  rcases classify w with eqn|⟨i,c,rfl⟩|h
  · rw [eqn,left_run] at diag
    simp at diag
    unfold start at *;omega
  · rw [single_run] at diag
    simp only [Prod.mk.injEq] at diag
    simp [singleR] at len
    have ub : 2^(block t+1) = 8*scale t := by rw [pow_succ,pow_block];ring
    have low : block t+2 ≤ c := by
      by_contra! small
      have hh := Nat.pow_le_pow_right (by decide : 0<2) (show c≤block t+1 by omega)
      rw [ub] at hh
      unfold start at *;omega
    have lb : 2^(block t+2) = 16*scale t := by rw [pow_add,pow_block];ring
    have hh := Nat.pow_le_pow_right (by decide : 0<2) low
    rw [lb] at hh
    unfold start block at *;omega
  · have hh := lower_count w (start t) 0
    rw [diag] at hh
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) h)).trans hh

def Shortest (p : State) (w : List Bool) (m : ℕ) : Prop :=
  run w p=(m,m) ∧ ∀ v z, run v p=(z,z) → w.length≤v.length

theorem family (t : ℕ) : (∃ w m, Shortest (start t,0) w m) ∧
    (∀ w m, Shortest (start t,0) w m → 16*scale t + 12*t + 8 ≤ m) ∧
    run (longWord t) (start t,0)=(16*scale t,16*scale t) := by
  classical
  obtain ⟨hs,hd⟩ := short_route t
  have possible : ∃ l, ∃ w m, w.length=l ∧ run w (start t,0)=(m,m) :=
    ⟨_,shortWord t,_,rfl,hd⟩
  obtain ⟨w,m,hl,hm⟩ := Nat.find_spec possible
  refine ⟨⟨w,m,hm,fun v z hv => hl.trans_le (Nat.find_min' possible ⟨v,z,rfl,hv⟩)⟩,?_,long_route t⟩
  intro v z hv
  have ub := (hv.2 _ _ hd).trans_eq hs
  have lb := short_lower t z v ub hv.1
  have hk := scale_lower t
  unfold start at lb
  omega

/-- Original table minimizes the endpoint among the walks of minimum length. -/
def TableEntry (p : State) (m : ℕ) : Prop :=
  (∃ w, Shortest p w m) ∧ ∀ v z, Shortest p v z → m≤z

theorem refutes_table_conjecture : ¬ ∀ n k : ℕ, k≤n →
    ∃ m, TableEntry (n,k) m ∧ ∀ v z, run v (n,k)=(z,z) → m≤z := by
  intro alleged
  obtain ⟨m,h,global⟩ := alleged (start 0) 0 (Nat.zero_le _)
  obtain ⟨w,hw⟩ := h.1
  have lb := (family 0).2.1 w m hw
  have ub := global _ _ (long_route 0)
  omega

#print axioms family
#print axioms refutes_table_conjecture
end Equalizing
