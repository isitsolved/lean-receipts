import Std
set_option autoImplicit false
namespace Grid

/-- All Boolean words in a fixed order. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_spec (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a t => cases a <;> simp [words,ih]

theorem prefix_nd (b : Bool) {L : List (List Bool)} (h : L.Nodup) :
    (L.map (b :: ·)).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    simp [ih nd,nm]

theorem words_nd (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨prefix_nd _ ih,prefix_nd _ ih,?_⟩
    intro x h y k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    simp

theorem words_len (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

def marks (n r : Nat) :=
  (words n).filter (fun w => w.count true == r)

theorem marks_spec (n r : Nat) (w : List Bool) :
    w ∈ marks n r ↔ w.length = n ∧ w.count true = r := by
  simp [marks,words_spec]

theorem marks_nd (n r : Nat) : (marks n r).Nodup :=
  (words_nd n).filter _

theorem marks_step (n r : Nat) :
    (marks (n+1) (r+1)).length = (marks n (r+1)).length + (marks n r).length := by
  unfold marks
  simp only [← List.countP_eq_length_filter,words,List.countP_append,List.countP_map,
    Function.comp_def,List.count_cons]
  simp

theorem marks_zero (n : Nat) : (marks n 0).length = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold marks at *
    simp only [← List.countP_eq_length_filter,words,List.countP_append,List.countP_map,
      Function.comp_def,List.count_cons] at *
    simpa using ih

theorem marks_one (n : Nat) : (marks n 1).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [marks_step,marks_zero,ih]

theorem marks_two (k : Nat) : 2 * (marks (k+1) 2).length = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [marks_step,marks_one,Nat.mul_add,ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

/-- Double column position and the rows of the other occupied columns. -/
def doubleCount (k : Nat) := (List.range (k+1)).length * (words k).length

/-- Two short gaps, k independent bits, and a nonzero pair of short-gap flips. -/
def singleCount (k : Nat) :=
  (marks (k+1) 2).length * (words k).length * ([(false,true),(true,false),(true,true)]).length

theorem beta (k : Nat) (hk : k ≥ 1) :
    singleCount k = 3*k*(k+1)*2^(k-1) := by
  have e : 2^k = 2*2^(k-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hk,Nat.pow_succ,Nat.mul_comm]
  unfold singleCount
  rw [words_len,e,← Nat.mul_assoc,Nat.mul_comm _ 2,marks_two]
  change k*(k+1)*2^(k-1)*3 = _
  ac_rfl

theorem strip_count (k : Nat) (hk : k ≥ 1) :
    doubleCount k + singleCount k = (k+1)*(3*k+2)*2^(k-1) := by
  have e : 2^k = 2*2^(k-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hk,Nat.pow_succ,Nat.mul_comm]
  rw [beta k hk,doubleCount,List.length_range,words_len,e,
    Nat.mul_add (k+1),Nat.add_mul _ _ (2^(k-1)), Nat.add_comm]
  congr 1 <;> ac_rfl
#print axioms strip_count
end Grid

