import Counts
import Classical
namespace FL
abbrev Word := List Bool

/-- true is north, false is east. -/
def rows (z : Nat) : Word → Seq
  | [] => []
  | true::w => rows (z+1) w
  | false::w => z :: rows z w

def heights (w : Word) : Seq := 1 :: rows 1 w
def north (w : Word) := w.count true
def east (w : Word) := w.count false

def write (z top : Nat) : Seq → Word
  | [] => List.replicate (top-z) true
  | a::as => List.replicate (a-z) true ++ false :: write a top as

theorem rows_ok (z : Nat) (w : Word) :
    Rise z (rows z w) ∧ (rows z w).length = east w ∧
    ∀ a ∈ rows z w, a ≤ z + north w := by
  induction w generalizing z with
  | nil => simp [rows,Rise,north,east]
  | cons n w ih =>
    cases n with
    | false =>
      obtain ⟨a,b,c⟩ := ih z
      simp [rows,Rise,a,b,east,north] at *
      exact c
    | true =>
      obtain ⟨a,b,c⟩ := ih (z+1)
      rw [rows,rise_iff]; rw [rise_iff] at a
      refine ⟨⟨a.1,fun x m => Nat.le_trans (by omega) (a.2 x m)⟩,?_,?_⟩
      · simpa [east] using b
      · intro x m; have d := c x m; simp [north] at *; omega

theorem boundaries (w : Word) : Boundary (heights w) := by
  exact ⟨((rise_iff ..).mp (show Rise 1 (heights w) from
    ⟨Nat.le_refl _,(rows_ok 1 w).1⟩)).1,rfl⟩

theorem write_rows (w : Word) (z : Nat) :
    write z (z+north w) (rows z w) = w := by
  induction w generalizing z with
  | nil => simp [write,north,rows]
  | cons n w ih =>
    cases n with
    | false =>
      have e : north (false::w) = north w := by simp [north]
      simp [rows,write,e,ih]
    | true =>
      have e : z + north (true::w) = z+1+north w := by simp [north]; omega
      rw [rows,e,← show true :: write (z+1) (z+1+north w) (rows (z+1) w) =
        true :: w from congrArg (List.cons true) (ih (z+1))]
      have le := (rows_ok (z+1) w).1
      generalize rows (z+1) w = q at le ⊢
      cases q with
      | nil =>
        rw [write,write,show z+1+north w-z = (z+1+north w-(z+1))+1 by omega,
          List.replicate_succ]
      | cons a as =>
        simp only [Rise] at le
        rw [write,write,show a-z = (a-(z+1))+1 by omega,List.replicate_succ,List.cons_append]

theorem rows_shift (w : Word) (z k : Nat) :
    rows z (List.replicate k true ++ w) = rows (z+k) w := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih,show z+1+k=z+(k+1) by omega]

theorem rows_write {s : Seq} {z top : Nat} (h : Rise z s) (le : z ≤ top)
    (bound : ∀ a ∈ s, a ≤ top) :
    rows z (write z top s) = s ∧ north (write z top s) = top-z := by
  induction s generalizing z with
  | nil =>
    rw [write]
    have r := rows_shift [] z (top-z)
    simp [rows] at r
    simp [r,north]
  | cons a as ih =>
    rw [Rise] at h
    simp only [List.forall_mem_cons] at bound
    obtain ⟨r,n⟩ := ih h.2 bound.1 bound.2
    rw [write,rows_shift,show z+(a-z)=a by omega,rows,r]
    simp [north] at n ⊢
    omega

def Under (B P : Word) : Prop :=
  east P = east B ∧ north P = north B ∧ Below (heights P) (heights B)

theorem under_iff (B P : Word) :
    Under B P ↔ north P = north B ∧ Bounded (heights B) (heights P) := by
  have a := rows_ok 1 P
  have b := rows_ok 1 B
  rw [Bounded,fits_iff,Under]
  simp only [heights,Rise,Nat.le_refl,true_and,a.1,List.length_cons,a.2,b.2,Nat.succ.injEq]
  unfold Below
  simp [a.2,and_left_comm]

def walkFlip (c : Seq) (B P : Word) : Word :=
  write 1 (1+north B) (transform c (heights B) (heights P)).tail

theorem reconstruct {B : Word} {s : Seq} (h : Bounded (heights B) s) :
    heights (write 1 (1+north B) s.tail) = s ∧
    north (write 1 (1+north B) s.tail) = north B := by
  have f := first_one (boundaries B) h
  cases s with
  | nil => simp [val] at f
  | cons x xs =>
    rw [at_zero] at f
    subst x
    simp only [heights,Bounded,Fits] at h
    have le := (fits_iff ..).mp h.2.2
    have ub : ∀ a ∈ xs, a ≤ 1 + north B := by
      intro a m
      obtain ⟨i,hi,rfl⟩ := member m
      exact Nat.le_trans (le.2.2 i hi) ((rows_ok 1 B).2.2 _ (at_mem (by omega)))
    obtain ⟨r,n⟩ := rows_write le.1 (by omega) ub
    simp [heights,r,n]

theorem word_symmetry {B P : Word} {c : Seq} (hc : Palette c) (h : Under B P) :
    let T := walkFlip c B
    Under B (T P) ∧ T (T P) = P ∧
    widths (heights (T P)) = widths (heights P) ∧
    other c (heights (T P)) = other c (heights P) ∧
    start c (heights (T P)) = returns c (heights B) (heights P) ∧
    returns c (heights B) (heights (T P)) = start c (heights P) := by
  obtain ⟨le,t⟩ := (under_iff ..).mp h
  obtain ⟨w,a,o,r,s,u⟩ := symmetry hc (boundaries B) t
  obtain ⟨k,n⟩ := reconstruct w
  have eq : heights (walkFlip c B P) = transform c (heights B) (heights P) := k
  dsimp only
  rw [eq]
  refine ⟨(under_iff ..).mpr ⟨n,by rw [eq]; exact w⟩,?_,a,o,s,u⟩
  rw [walkFlip,eq,r,← le]
  exact write_rows P 1

theorem word71 {B P : Word} {l : Seq} (hl : Positive l) (h : Under B P) :
    let C := sums l
    let T := walkFlip C B
    (∀ k, k ≤ start C (heights P) ↔
      k ≤ C.length ∧ ∀ i, i < k → val C i ∈ floors (heights P)) ∧
    Under B (T P) ∧ T (T P) = P ∧
    widths (heights (T P)) = widths (heights P) ∧
    other C (heights (T P)) = other C (heights P) ∧
    start C (heights (T P)) = returns C (heights B) (heights P) ∧
    returns C (heights B) (heights (T P)) = start C (heights P) :=
  ⟨(problem71 hl (boundaries B) ((under_iff ..).mp h).2).1,
   word_symmetry (palette hl) h⟩
end FL
