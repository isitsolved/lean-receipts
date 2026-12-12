import Hobbs.R2.TErase

/-! Recognition of an explicit circuit and exhaustive coverage of the
short cycle through the last row. The search follows only simple paths. -/
namespace Hobbs.MiddleGraph
namespace Search
variable {T : Table} {K : Family} {I X U A : Band} {x y r i fuel : Nat}

def step (T : Table) (i x : Nat) : Option Nat :=
  if fromAt T i = x then some (toAt T i)
  else if toAt T i = x then some (fromAt T i) else none

theorem moves (h : usable T i x y) : step T i x = some y := by
  have s : (fromAt T i = x ∧ toAt T i = y) ∨ (fromAt T i = y ∧ toAt T i = x) := h.2
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [step]
  · unfold step
    split <;> simp_all

def directed (T : Table) (r : Nat) : Band → Band → Bool
  | [], [] => true
  | i::I, x::X => i < T.length && step T i x == some (X.head?.getD r) && directed T r I X
  | _, _ => false

theorem directed_sound (ok : directed T r I X = true) : follows T r I X := by
  induction I generalizing X with
  | nil => cases X <;> simp_all [directed,follows]
  | cons a L ih =>
    cases X with
    | nil => simp [directed] at ok
    | cons b Y =>
      simp only [directed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      obtain ⟨⟨l,d⟩,t⟩ := ok
      rw [follows]
      refine ⟨⟨l,?_⟩,ih t⟩
      unfold step at d
      split at d
      · exact .inl ⟨by assumption,Option.some.inj d⟩
      · split at d
        · exact .inr ⟨Option.some.inj d,by assumption⟩
        · contradiction

def cert (T : Table) (I : Band) (w : Band × Band) : Bool :=
  match w.2 with
  | [] => false
  | x::X => I.isPerm w.1 && decide w.1.Nodup && decide (x::X).Nodup &&
    directed T x w.1 (x::X)

theorem cert_cycle {w : Band × Band} (a : cert T I w = true) : Cycle T I := by
  rcases w with ⟨J,Y⟩
  cases Y with
  | nil => contradiction
  | cons x X =>
    simp only [cert,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq] at a
    exact ⟨J,a.1.1.1,a.1.1.2,x,X,a.1.2,directed_sound a.2⟩

def walk (T : Table) (K : Family) (r : Nat) : Nat → Nat → Band → Band → Bool
  | 0, _, _, _ => true
  | n+1, x, U, A =>
    let choices := if U.isEmpty then [T.length-1] else List.range T.length
    choices.all fun i =>
      if U.contains i then true else
      match step T i x with
      | none => true
      | some y =>
        if y = r then K.any ((U ++ [i]).isPerm ·)
        else if (x::A).contains y then true
        else walk T K r n y (U ++ [i]) (A ++ [x])

theorem walk_sound (test : walk T K r fuel x U A = true)
    (non : follows T r I (x::X)) (bound : I.length ≤ fuel)
    (ed : (U ++ I).Nodup) (vs : (A ++ x::X).Nodup) (root : r ∈ A ++ [x])
    (init : U = [] → I.head? = some (T.length-1)) :
    ∃ q ∈ K, (U ++ I).Perm q := by
  induction fuel generalizing I X x U A with
  | zero =>
    cases I <;> simp_all [follows]
  | succ n ih =>
    cases I with
    | nil => contradiction
    | cons i I =>
      rw [follows] at non
      have good : i ∈ (if U.isEmpty then [T.length-1] else List.range T.length) := by
        split
        · rename_i e
          exact List.mem_singleton.mpr (Option.some.inj (init (List.isEmpty_iff.mp e)))
        · exact List.mem_range.mpr non.1.1
      rw [walk] at test
      have go := List.all_eq_true.mp test i good
      have un : i ∉ U := by
        have hh := List.nodup_append.mp ed
        exact fun h => hh.2.2 i h _ List.mem_cons_self rfl
      rw [if_neg (by simpa using un),moves non.1] at go
      cases X with
      | nil =>
        cases I with
        | cons _ _ => simp [follows] at non
        | nil =>
          simp only [List.head?_nil,Option.getD_none,↓reduceIte,List.any_eq_true,
            List.isPerm_iff] at go
          exact go
      | cons y X =>
        have split : ((A ++ [x]) ++ y::X).Nodup := by simpa using vs
        have no : y ∉ A ++ [x] := by
          have hh := List.nodup_append.mp split
          exact fun h => hh.2.2 y h _ List.mem_cons_self rfl
        have yr : y ≠ r := fun e => no (e.symm ▸ root)
        have ny : y ∉ x::A := by simpa [List.mem_append,or_comm] using no
        change (if y = r then _ else if (x::A).contains y then _ else _) = true at go
        rw [if_neg yr,if_neg (by simpa using ny)] at go
        have nroot : r ∈ (A ++ [x]) ++ [y] := List.mem_append_left _ root
        have len : I.length ≤ n := by simpa using bound
        have ans := ih go non.2 len (by simpa using ed) split nroot (by simp)
        simpa using ans

def covers (T : Table) (K : Family) :=
  let t := T.length-1
  walk T K (fromAt T t) T.length (fromAt T t) [] [] &&
    walk T K (toAt T t) T.length (toAt T t) [] []

theorem covers_sound (test : covers T K = true) (s : Circuit T I)
    (hd : I.head? = some (T.length-1)) : ∃ q ∈ K, I.Perm q := by
  obtain ⟨nd,x,X,vs,f⟩ := s
  have len : I.length ≤ T.length := by
    have q : I ⊆ List.range T.length := fun i m => List.mem_range.mpr (follows_bounds f i m)
    simpa using nd.length_le_of_subset q
  have either : fromAt T (T.length-1) = x ∨ toAt T (T.length-1) = x := by
    cases I with
    | nil => contradiction
    | cons i L =>
      have := Option.some.inj hd
      subst i
      rw [follows] at f
      exact f.1.2.imp And.left And.right
  have h := Bool.and_eq_true _ _ |>.mp test
  have chk : walk T K x T.length x [] [] = true := by
    rcases either with rfl|rfl
    · exact h.1
    · exact h.2
  exact walk_sound chk f len nd vs (by simp) (fun _ => hd)

end Search
end Hobbs.MiddleGraph
