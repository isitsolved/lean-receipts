import Classification
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Trip
theorem normalAdd (a b : Nat) : Nat.add a b = a + b := rfl
abbrev fibM := M Fib.f
abbrev narM := M Nar.f
theorem fmono (i : Nat) : fibM i ≤ fibM (i+1) := by
  cases i with
  | zero => exact (by decide)
  | succ i => unfold fibM; rw [Fib.fibonacci]; omega
def FB (i : Nat) (x : V) :=
  x.1 ≤ fibM i ∧ x.2.1 ≤ fibM i ∧ x.2.2 ≤ fibM i ∧
  x.1+x.2.1 ≤ fibM (i+1) ∧ x.1+x.2.2 ≤ fibM (i+1) ∧ x.2.1+x.2.2 ≤ fibM (i+1)
theorem fb {F : Rule} {i : Nat} {x : V} (h : Reach F i x) : FB i x := by
  induction h with
  | zero => unfold FB; decide
  | @next n x b _ ih =>
    have e : fibM (n+1+1) = fibM (n+1) + fibM n := Fib.fibonacci n
    have le := fmono n
    unfold FB at *
    cases b
    · cases p : F.1 <;> simp only [step,go,perm,normalAdd,p,Bool.false_eq_true,↓reduceIte] <;> omega
    · cases p : F.2 <;> simp only [step,go,perm,normalAdd,p,↓reduceIte] <;> omega
theorem fibExact (F : Rule) (h : F.1 = .p12 ∨ F.2 = .p13) : M F = fibM := by
  have att (n : Nat) : ∃ x, Reach F n x ∧ peak x = fibM n := by
    rcases h with h|h
    · have a (k : Nat) : Reach F (k+1) (fibM k,1,fibM (k+1)) := by
        induction k with
        | zero =>
          have e := Reach.next false (Reach.zero (F := F))
          simp only [step,go,perm,normalAdd,h,Bool.false_eq_true,↓reduceIte] at e
          exact e
        | succ k ih =>
          have e := Reach.next false ih
          rw [show fibM (k+2) = fibM (k+1) + fibM k from Fib.fibonacci k]
          simp only [step,go,perm,normalAdd,h,Bool.false_eq_true,↓reduceIte] at e
          rw [Nat.add_comm (fibM k) (fibM (k+1))] at e
          exact e
      cases n with
      | zero => exact ⟨_,.zero,rfl⟩
      | succ k =>
        refine ⟨_,a k,?_⟩
        have le := fmono k
        have t := fb (a k)
        simp only [FB] at t
        simp only [peak]; omega
    · have a (k : Nat) : Reach F (k+1) (fibM (k+1),1,fibM k) := by
        induction k with
        | zero =>
          have e := Reach.next true (Reach.zero (F := F))
          simp only [step,go,perm,normalAdd,h,↓reduceIte] at e
          exact e
        | succ k ih =>
          have e := Reach.next true ih
          rw [show fibM (k+2) = fibM (k+1) + fibM k from Fib.fibonacci k]
          simp only [step,go,perm,normalAdd,h,↓reduceIte] at e
          exact e
      cases n with
      | zero => exact ⟨_,.zero,rfl⟩
      | succ k =>
        refine ⟨_,a k,?_⟩
        have le := fmono k
        have t := fb (a k)
        simp only [FB] at t
        simp only [peak]; omega
  funext n
  apply M_eq
  obtain ⟨x,hx,hp⟩ := att n
  refine ⟨⟨x,hx,hp⟩,fun x hx => ?_⟩
  have a := fb hx
  unfold FB at a
  unfold peak
  omega

theorem nar3 (i : Nat) : narM (i+3) = narM (i+2) + narM i := Nar.recTail (i+3) (by omega)
theorem nmono (i : Nat) : narM i ≤ narM (i+1) := by
  match i with
  | 0 | 1 => decide
  | k+2 => rw [nar3]; omega
def NB (n : Nat) (x : V) :=
  x.1 ≤ narM n ∧ x.2.1 ≤ narM n ∧ x.2.2 ≤ narM n ∧
  x.1+x.2.1 ≤ narM (n+2) ∧ x.1+x.2.2 ≤ narM (n+1) ∧ x.2.1+x.2.2 ≤ narM (n+2) ∧
  x.1+x.2.1+x.2.2 ≤ narM (n+2)
theorem nb {q : Perm} (hq : q = .p23 ∨ q = .p123 ∨ q = .p132)
    {n : Nat} {x : V} (h : Reach (.e,q) n x) : NB n x := by
  induction h with
  | zero => unfold NB; decide
  | @next i x b _ ih =>
    have e := nar3 i
    have le := nmono i
    have le' : narM (i+1) ≤ narM (i+2) := nmono (i+1)
    change NB (i+1) _
    unfold NB
    simp only [Nat.add_assoc,Nat.reduceAdd]
    
    unfold NB at ih
    cases b
    · simp only [step,go,perm,normalAdd,Bool.false_eq_true,↓reduceIte]; omega
    · rcases hq with rfl|rfl|rfl <;> simp only [step,go,perm,normalAdd,↓reduceIte] <;> omega

def extreme : Nat → V
  | 0 => root
  | i+1 => step (.e,.e) false (extreme i)
theorem path (q : Perm) (i : Nat) : Reach (.e,q) i (extreme i) := by
  induction i with
  | zero => exact .zero
  | succ i ih => exact Reach.next false ih
theorem xp (i : Nat) : extreme (i+2) = (narM i,narM (i+1),narM (i+2)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step (.e,.e) false (extreme (i+2)) = _
    rw [ih,nar3]
    simp only [step,go,perm,normalAdd,Bool.false_eq_true,↓reduceIte,Nat.add_comm (narM i) (narM (i+2))]
theorem sortedX (n : Nat) :
    (extreme n).1 ≤ (extreme n).2.1 ∧ (extreme n).2.1 ≤ (extreme n).2.2 ∧
    peak (extreme n) = narM n := by
  match n with
  | 0 | 1 => decide
  | k+2 =>
    rw [xp]
    have a := nmono k
    have b : narM (k+1) ≤ narM (k+2) := nmono (k+1)
    unfold peak
    simp only
    omega
theorem domX {q : Perm} (hq : q = .e ∨ q = .p12) {n : Nat} {v : V}
    (h : Reach (.e,q) n v) : below v (extreme n) := by
  induction h with
  | zero => unfold below; decide
  | @next i x b _ ih =>
    apply trans (mono _ b ih)
    have hh := sortedX i
    rcases hq with rfl|rfl <;> cases b <;>
      simp only [below,extreme,step,go,perm,normalAdd,Bool.false_eq_true,↓reduceIte] <;> omega
theorem narExact (q : Perm) (hq : q ≠ .p13) : M (.e,q) = narM := by
  funext n
  apply M_eq
  refine ⟨⟨_,path q n,(sortedX n).2.2⟩,fun x hx => ?_⟩
  by_cases h : q = .e ∨ q = .p12
  · have a := domX h hx
    have b := (sortedX n).2.2
    unfold below at a
    unfold peak at *
    omega
  · have a := nb (by cases q <;> simp_all) hx
    unfold NB at a
    unfold peak
    omega
end Trip
