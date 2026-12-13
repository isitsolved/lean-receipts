import Std

/- Integer comparison lemmas for odd Collatz mismatch deadlines.

These theorems concern counts and powers of natural numbers. They isolate
the arithmetic in Sections 2 and 3 of the article. The hypotheses are explicit.
No termination, record completeness, or orbit search is certified by this file.
The signed deficit inequality 2*o-e ≤ L is written 2*o ≤ e+L. -/

namespace Mismatch

private theorem pow4 (n : Nat) : 4^n = 2^(2*n) := by
  rw [Nat.pow_mul]

private theorem grow (n : Nat) : 3^n ≤ 4^n :=
  Nat.pow_le_pow_left (by decide) n

private theorem growStrict (n : Nat) (hn : 0<n) : 4*3^n ≤ 3*4^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have := grow n
    omega

/-- Compare an input n to an earlier delay record r. The two residue
    hypotheses express R(n) ≥ 1 and R(r) < 4/3 in integer arithmetic.
    The theorem also covers even inputs. -/
theorem recordOrder (n r o e p f : Nat) (order : r≤n)
    (delay : o+e ≤ p+f) (lower : 3^o*n ≤ 2^e)
    (upper : 3*2^f < 4*3^p*r) :
    o≤p ∧ 2*o+f ≤ 2*p+e ∧
    (2*o+f = 2*p+e → o=p ∧ e=f ∧ 3*2^e < 4*3^o*n) := by
  have sub : 3^o*r ≤ 2^e := Nat.le_trans (Nat.mul_le_mul_left _ order) lower
  have op : o≤p := by
    apply Classical.byContradiction
    intro h
    have A := Nat.mul_le_mul_right r
      (Nat.pow_le_pow_right (n:=3) (by decide) (show p+1 ≤ o by omega))
    rw [Nat.pow_succ, Nat.mul_right_comm] at A
    have B := Nat.pow_le_pow_right (n:=2) (by decide) (show e≤f by omega)
    rw [Nat.mul_assoc] at upper
    omega
  let k := p-o
  have pk : p=o+k := by dsimp [k]; omega
  have C : 3*2^f < 4*(3^k*2^e) := by
    apply Nat.lt_of_lt_of_le upper
    rw [pk,Nat.pow_add]
    calc
      _ = 4*(3^k*(3^o*r)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub)
  have limit : f ≤ 2*k+e := by
    apply Classical.byContradiction
    intro h
    have A := Nat.pow_le_pow_right (n:=2) (by decide) (show 2*k+e+1≤f by omega)
    rw [Nat.pow_succ, Nat.pow_add, ← pow4] at A
    have B := Nat.mul_le_mul_right (2^e) (grow k)
    omega
  refine ⟨op, by omega, ?_⟩
  intro tie
  have eq : o=p := by
    apply Classical.byContradiction
    intro h
    have A := Nat.mul_le_mul_right (2^e) (growStrict k (by omega))
    rw [show f=2*k+e by omega, Nat.pow_add, ← pow4] at C
    simp only [Nat.mul_assoc] at A
    omega
  have ef : e=f := by omega
  refine ⟨eq,ef,?_⟩
  rw [ef,eq]
  exact Nat.lt_of_lt_of_le upper (Nat.mul_le_mul_left _ order)

/-- An integral characterization of the threshold
    1 + floor((d+L)/log_2(4/3)). -/
structure Threshold (d L N : Nat) : Prop where
  crossed : 3^N * 2^(d+L) < 4^N
  least : ∀ n : Nat, n<N → 4^n ≤ 3^n * 2^(d+L)

theorem Threshold.after {d L N : Nat} (H : Threshold d L N)
    (n : Nat) (le : N≤n) : 3^n * 2^(d+L) < 4^n := by
  have A := Nat.mul_lt_mul_of_pos_right H.crossed
    (Nat.pow_pos (a:=3) (n:=n-N) (by decide))
  have B := Nat.mul_le_mul_left (4^N) (grow (n-N))
  have C := Nat.lt_of_lt_of_le A B
  rw [Nat.mul_right_comm, ← Nat.pow_add, ← Nat.pow_add, show N+(n-N)=n by omega] at C
  exact C

private theorem recordBridge (d L r o e : Nat)
    (adm : 2^d*r < 3^d) (upper : 3*2^e < 4*3^o*r) :
    3*2^(2*d+e+L) < 4*(3^(d+o) * 2^(d+L)) := by
  have A := Nat.mul_lt_mul_of_pos_right upper
    (Nat.pow_pos (a:=2) (n:=d) (by decide))
  have B := Nat.mul_le_mul_left (4*3^o) (Nat.le_of_lt adm)
  rw [Nat.mul_assoc (4*3^o), Nat.mul_comm r] at A
  have C : 3*2^e*2^d < 4*3^o*3^d := by
    exact Nat.lt_of_lt_of_le A (by simpa [Nat.mul_assoc] using B)
  have D := Nat.mul_lt_mul_of_pos_right C
    (Nat.pow_pos (a:=2) (n:=d+L) (by decide))
  rw [show 2*d+e+L=e+(d+(d+L)) by omega, Nat.pow_add, Nat.pow_add 2 d (d+L),
    Nat.pow_add 3 d o]
  calc
    _ = 3*2^e*2^d*2^(d+L) := by ac_rfl
    _ < 4*3^o*3^d*2^(d+L) := D
    _ = _ := by ac_rfl

/-- A record with deficit at most L reaches 1 within N-d odd updates.
    Equality in the time bound forces equality in the deficit bound. -/
theorem recordTime (d L N r o e : Nat) (H : Threshold d L N)
    (adm : 2^d*r < 3^d) (upper : 3*2^e < 4*3^o*r) (lim : 2*o ≤ e+L) :
    d+o≤N ∧ (d+o=N → 2*o=e+L) := by
  have A := recordBridge d L r o e adm upper
  have B := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2*(d+o)≤2*d+e+L by omega)
  rw [← pow4] at B
  constructor
  · apply Classical.byContradiction
    intro bad
    obtain ⟨m,hm⟩ : ∃ m, d+o=m+1 := ⟨d+o-1,by omega⟩
    have C := H.after m (by omega)
    rw [hm,Nat.pow_succ,Nat.mul_right_comm (3^m)] at A
    rw [hm,Nat.pow_succ] at B
    omega
  · intro hn
    apply Classical.byContradiction
    intro bad
    have C := H.after (d+o) (by omega)
    have D := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 2*(d+o)+1≤2*d+e+L by omega)
    rw [Nat.pow_succ, ← pow4] at D
    omega

/-- The comparison and terminal bound for an arbitrary member of the record
    interval. Here p,f are the counts for the record and o,e for n. -/
theorem profile (d L N n r o e p f : Nat) (H : Threshold d L N)
    (order : r≤n) (delay : o+e ≤ p+f) (lower : 3^o*n ≤ 2^e)
    (adm : 2^d*r < 3^d) (upper : 3*2^f < 4*3^p*r)
    (lim : 2*p ≤ f+L) :
    2*o≤e+L ∧ d+o≤N ∧ (d+o=N → 2*o=e+L) ∧
    (2*o=e+L → o=p ∧ e=f ∧ 3*2^e < 4*3^o*n) := by
  obtain ⟨op,le,tie⟩ := recordOrder n r o e p f order delay lower upper
  obtain ⟨time,bound⟩ := recordTime d L N r p f H adm upper lim
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hn
    have := bound (by omega)
    omega
  · intro eq
    exact tie (by omega)

/-- Before first arrival at 1 the residue inequality and an odd state
    of at least 3 rule out any premature crossing. -/
theorem noEarly (d t m S u : Nat) (adm : 2^d*t < 3^d)
    (state : 3 ≤ u) (residue : 3*2^S*u < 4*3^m*t) :
    2^(d+S)<3^(d+m) := by
  have A := Nat.mul_lt_mul_of_pos_right residue
    (Nat.pow_pos (a:=2) (n:=d) (by decide))
  have B := Nat.mul_le_mul_left (4*3^m) (Nat.le_of_lt adm)
  have C := Nat.mul_le_mul_left (3*2^S*2^d) state
  rw [Nat.mul_right_comm, Nat.mul_assoc (4*3^m), Nat.mul_comm t] at A
  have D := Nat.lt_of_lt_of_le A B
  rw [Nat.pow_add, Nat.pow_add 3, Nat.mul_comm (2^d), Nat.mul_comm (3^d)]
  simp only [Nat.mul_assoc 3, Nat.mul_assoc 4, Nat.mul_assoc (2^S)] at C D
  rw [← Nat.mul_assoc (2^S) (2^d) 3] at C
  omega

theorem terminalDrop (d L N o e m S : Nat) (H : Threshold d L N)
    (lim : 2*o ≤ e+L) (time : d+m=N)
    (tail : S+2*o=e+2*m) : 3^(d+m) < 2^(d+S) := by
  have A := H.after (d+m) (by omega)
  rw [pow4] at A
  have B := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2*(d+m)≤d+S+(d+L) by omega)
  rw [Nat.pow_add 2 (d+S)] at B
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le A B)

theorem terminalEarlier (d L N o e m S : Nat) (H : Threshold d L N)
    (lim : 2*o < e+L) (time : d+m+1=N)
    (tail : S+2*o=e+2*m) : 3^(d+m) < 2^(d+S) := by
  have A := H.after (d+m+1) (by omega)
  rw [Nat.pow_succ,Nat.mul_right_comm, Nat.pow_succ, pow4] at A
  have B := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2*(d+m)+1≤d+S+(d+L) by omega)
  rw [Nat.pow_succ,Nat.pow_add 2 (d+S)] at B
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(d+L))
  omega

theorem terminalBefore (d L N o e m S : Nat) (H : Threshold d L N)
    (tie : 2*o = e+L) (time : d+m<N)
    (tail : S+2*o=e+2*m) : 2^(d+S) ≤ 3^(d+m) := by
  have A := H.least _ time
  rw [pow4, show 2*(d+m)=d+S+(d+L) by omega,Nat.pow_add 2 (d+S)] at A
  exact Nat.le_of_mul_le_mul_right A (Nat.pow_pos (by decide))

theorem Threshold.later {d L N : Nat} (H : Threshold d L N) : d<N := by
  apply Classical.byContradiction
  intro bad
  have A := Nat.mul_le_mul_left (3^N) (Nat.pow_le_pow_right
    (n:=2) (by decide) (show N≤d+L by omega))
  have B := Nat.pow_le_pow_left (show 4≤3*2 by decide) N
  rw [Nat.mul_pow] at B
  exact Nat.not_le_of_gt H.crossed (Nat.le_trans B A)

/-- An odd trajectory with explicitly stated count data. The scaled recurrence
    is the equation 2^(S(i+1)-S i) * y(i+1) = 3*y(i)+1 after clearing
    denominators. The terminal tail records the two halvings in U(1)=1.
    The first-passage calculation needs only these identities and inequalities. -/
structure Trajectory (n o e : Nat) (y S : Nat → Nat) : Prop where
  start : y 0=n
  zero : S 0=0
  step : ∀ i, 2^(S (i+1))*y (i+1) = 3*(2^(S i)*y i) + 2^(S i)
  before : ∀ i, i<o → 3≤y i
  endState : y o=1
  endCount : S o=e
  after : ∀ i, o≤i → S (i+1)=S i+2

namespace Trajectory
variable {n o e : Nat} {y S : Nat → Nat} (T : Trajectory n o e y S)
include T

private theorem grows (i k : Nat) :
    3^k*(2^(S i)*y i) ≤ 2^(S (i+k))*y (i+k) := by
  induction k with
  | zero => simp
  | succ k rec =>
    rw [← Nat.add_assoc,T.step,Nat.pow_succ,Nat.mul_right_comm]
    rw [Nat.mul_comm _ 3]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 rec) (Nat.le_add_right _ _)

theorem lower : 3^o*n ≤ 2^e := by
  have A := T.grows 0 o
  simpa [T.zero,T.start,T.endCount,T.endState] using A

theorem prefixBound (i : Nat) (le : i≤o) (residue : 3*2^e < 4*3^o*n) :
    3*2^(S i)*y i < 4*3^i*n := by
  have A := T.grows i (o-i)
  rw [show i+(o-i)=o by omega,T.endCount,T.endState,Nat.mul_one] at A
  have B := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 A) residue
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(o-i))
  calc
    _ = 3*(3^(o-i)*(2^(S i)*y i)) := by ac_rfl
    _ < 4*3^o*n := B
    _ = 4*3^((o-i)+i)*n := by rw [show o-i+i=o by omega]
    _ = _ := by rw [Nat.pow_add]; ac_rfl

theorem tail (i : Nat) (le : o≤i) : S i+2*o=e+2*i := by
  have aux : ∀ k, S (o+k) = e+2*k := by
    intro k
    induction k with
    | zero => simp [T.endCount]
    | succ k rec =>
      rw [← Nat.add_assoc, T.after (o+k) (by omega), rec]
      omega
  have A := aux (i-o)
  rw [show o+(i-o)=i by omega] at A
  omega

end Trajectory

/-- Integer first-passage criterion. The record has odd/even counts p,f.
    It dominates the delay of n and has deficit at most L. The input n
    follows the scaled recurrence. The theorem includes the N-d endpoint
    test and characterizes exactly when all earlier tests fail. -/
theorem firstPassage (d L N n r o e p f : Nat) (y S : Nat → Nat)
    (H : Threshold d L N) (T : Trajectory n o e y S)
    (adm : 2^d*n < 3^d) (order : r≤n) (delay : o+e ≤ p+f)
    (upper : 3*2^f < 4*3^p*r) (lim : 2*p ≤ f+L) :
    3^N < 2^(d+S (N-d)) ∧
    ((∀ m, d+m<N → 2^(d+S m) ≤ 3^(d+m)) ↔ 2*o=e+L) := by
  have admr := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^d) order) adm
  obtain ⟨bound,time,tight,tie⟩ := profile d L N n r o e p f H order delay T.lower
    admr upper lim
  have late := H.later
  constructor
  · have A := terminalDrop d L N o e (N-d) (S (N-d)) H bound (by omega)
      (T.tail (N-d) (by omega))
    rwa [show d+(N-d)=N by omega] at A
  constructor
  · intro earlier
    apply Classical.byContradiction
    intro ne
    have lo : d+o<N := by omega
    let m := N-d-1
    have high : d+m+1=N := by dsimp [m]; omega
    have A := terminalEarlier d L N o e m (S m) H (by omega) high (T.tail m (by omega))
    exact Nat.not_le_of_gt A (earlier m (by omega))
  · intro eq m small
    by_cases after : o≤m
    · exact terminalBefore d L N o e m (S m) H eq small (T.tail m after)
    have res := T.prefixBound m (by omega) (tie eq).2.2
    exact Nat.le_of_lt (noEarly d n m (S m) (y m) adm (T.before m (by omega)) res)

/-- One ordinary odd operation followed by v halvings ending at an odd
    output, at every date. The count o is the first odd date at 1 and
    e is the total number of halvings then. -/
structure OddTrace (n o e : Nat) (y S : Nat → Nat) : Prop where
  start : y 0=n
  odd : ∀ i, y i%2=1
  zero : S 0=0
  first : ∀ i, i<o → y i≠1
  stop : y o=1
  count : S o=e
  step : ∀ i, ∃ v : Nat, 0<v ∧ S (i+1)=S i+v ∧ 2^v*y (i+1)=3*y i+1

private theorem loopAtOne (v x : Nat) (pos : 0<v) (odd : x%2=1)
    (step : 2^v*x=4) : v=2 ∧ x=1 := by
  have hi : v≤2 := by
    apply Classical.byContradiction
    intro h
    have A := Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤v by omega)
    have B := Nat.mul_le_mul_left (2^v) (show 1≤x by omega)
    rw [Nat.mul_one,step] at B
    omega
  rcases (show v=1 ∨ v=2 by omega) with hv|hv
  · rw [hv] at step
    omega
  · rw [hv] at step
    omega

theorem OddTrace.toTrajectory {n o e : Nat} {y S : Nat → Nat}
    (T : OddTrace n o e y S) : Trajectory n o e y S := by
  refine ⟨T.start,T.zero,?_,?_,T.stop,T.count,?_⟩
  · intro i
    obtain ⟨v,_,count,act⟩ := T.step i
    rw [count,Nat.pow_add,Nat.mul_assoc,act,Nat.mul_add,Nat.mul_one]
    exact congrArg (fun z => z+2^S i) (by ac_rfl)
  · intro i h
    have := T.odd i
    have := T.first i h
    omega
  · have stay : ∀ k, y (o+k)=1 := by
      intro k
      induction k with
      | zero => simpa using T.stop
      | succ k rec =>
        obtain ⟨v,pos,_,act⟩ := T.step (o+k)
        rw [rec] at act
        rw [← Nat.add_assoc]
        exact (loopAtOne v _ pos (T.odd _) act).2
    intro i le
    obtain ⟨v,pos,count,act⟩ := T.step i
    have one := stay (i-o)
    rw [show o+(i-o)=i by omega] at one
    rw [one] at act
    exact count.trans (congrArg (fun v => S i+v) (loopAtOne v _ pos (T.odd _) act).1)

/-- First passage, stated for an odd trajectory of the ordinary map.
    This uses only the sharp real threshold written as a power comparison,
    the finite stopping data, and a single earlier delay-record bound. -/
theorem oddFirstPassage (d L N n r o e p f : Nat) (y S : Nat → Nat)
    (H : Threshold d L N) (T : OddTrace n o e y S)
    (adm : 2^d*(n+1) < 3^d) (order : r≤n) (delay : o+e ≤ p+f)
    (upper : 3*2^f < 4*3^p*r) (lim : 2*p ≤ f+L) :
    3^N < 2^(d+S (N-d)) ∧
    ((∀ m, d+m<N → 2^(d+S m) ≤ 3^(d+m)) ↔ 2*o=e+L) :=
  firstPassage d L N n r o e p f y S H T.toTrajectory
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ n)) adm)
    order delay upper lim

#print axioms recordOrder
#print axioms profile
#print axioms firstPassage
#print axioms oddFirstPassage

end Mismatch
