import UniqueCut
import Schroeder
set_option autoImplicit false
namespace Grid

/-- Number of plots of size n+1 with a direct cut. -/
def dirNum : Nat → Nat
  | 0 => 0
  | n+1 => (((List.range (n+1)).attach).map (fun i =>
      (if i.val = 0 then 1 else dirNum i.val) *
      (if n-i.val = 0 then 1 else 2 * dirNum (n-i.val)))).sum
termination_by n => n
decreasing_by
  all_goals first | omega | have := List.mem_range.mp i.property; omega

def aNum (i : Nat) := if i=0 then 1 else 2*dirNum i
def freeNum (i : Nat) := if i=0 then 1 else dirNum i

theorem dir_step (n : Nat) : dirNum (n+1) = cuts freeNum aNum n := by
  rw [dirNum]
  unfold cuts
  exact congrArg List.sum (List.attach_map_val (l:=List.range (n+1))
    (f:=fun i => freeNum i * aNum (n-i)))

theorem canonical_counts : Canonical aNum dirNum := by
  refine ⟨by simp [aNum],by rw [dirNum],fun n => by simp [aNum],?_⟩
  have e : (fun i => aNum i - dirNum i) = freeNum := by
    funext i
    by_cases h : i=0
    · subst i; simp [aNum,freeNum,dirNum]
    · simp [freeNum,aNum,h]; omega
  rw [e]
  exact dir_step

theorem compose_count (d : Bool) (x y i j : Nat)
    (u : Counts (Free d x (low d y j) i) (freeNum i))
    (v : Counts (Gen (next x i) (high d y i) j) (aNum j)) :
    Counts (Piece d x y i j) (freeNum i * aNum j) := by
  apply u.prod v cup
  intro A B C D f g h k eq
  apply cup_cut (x+2*i) _ _ _ _ eq
  · exact fun _ _ z => (f.1.bound z).1.2
  · intro l t z; have := (g.bound z).1.1; simp only [box,next] at this; omega
  · exact fun _ _ z => (h.1.bound z).1.2
  · intro l t z; have := (k.bound z).1.1; simp only [box,next] at this; omega

theorem split_count (d : Bool) (x y n : Nat)
    (f : ∀ i, i ≤ n → ∀ u v, Counts (Free d u v i) (freeNum i))
    (g : ∀ i, i ≤ n → ∀ u v, Counts (Gen u v i) (aNum i)) :
    Counts (Dir d x y (n+1)) (dirNum (n+1)) := by
  rw [dir_step]
  have c := count_sum (fun i => Piece d x y i (n-i)) (fun i => freeNum i * aNum (n-i))
    (List.range (n+1)) List.nodup_range
    (fun i z => compose_count d x y i (n-i) (f i (Nat.le_of_lt_succ (List.mem_range.mp z)) _ _)
      (g (n-i) (by omega) _ _))
    (fun _ _ _ _ _ p q => unique_cut p q)
  apply c.congr
  intro S
  constructor
  · rintro ⟨i,e,p⟩
    have := List.mem_range.mp e
    have z := piece_dir p
    rwa [show i+(n-i)+1=n+1 by omega] at z
  · intro p
    obtain ⟨a,b,e,t⟩ := first_cut p
    exact ⟨a,List.mem_range.mpr (by omega),by rwa [show n-a=b by omega]⟩

theorem all_counts (n : Nat) : (∀ x y, Counts (Gen x y n) (aNum n)) ∧
    (∀ d x y, Counts (Free d x y n) (freeNum n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      constructor
      · intro x y; exact (one _).congr (fun S => (gen_zero x y S).symm)
      · intro d x y; exact (one _).congr (fun S => (free_zero d x y S).symm)
    | succ k =>
      have p (d : Bool) (x y : Nat) := split_count d x y k
        (fun i z => (ih i (by omega)).2 d) (fun i z => (ih i (by omega)).1)
      constructor
      · intro x y
        have s := (p true x y).plus (p false x y) (fun _ a b => oppose a.1 a.2 b.2)
        rw [show aNum (k+1)=dirNum (k+1)+dirNum (k+1) by simp [aNum]; omega]
        apply s.congr
        intro S
        exact ⟨fun u => u.elim (fun f => f.1) (fun f => f.1),fun u => u.pos (by omega)⟩
      · intro d x y
        rw [show freeNum (k+1)=dirNum (k+1) by simp [freeNum]]
        exact (p (!d) x y).congr (fun S => (free_iff d x y k S).symm)

/-- Unconditional enumeration of all optimal square seed sets. -/
theorem square_exact : Large aNum ∧ ∀ k, Counts (Optimal (board (2*k) (2*k))) (aNum k) := by
  refine ⟨schroeder canonical_counts,fun k => ?_⟩
  rw [← frame_eq]
  exact ((all_counts k).1 0 0).congr (fun S => (optimal_iff_gen k S).symm)

theorem square_schroeder (R : Nat → Nat) (r : Large R) (k : Nat) :
    Counts (Optimal (board (2*k) (2*k))) (R k) := by
  rw [large_unique r square_exact.1]
  exact square_exact.2 k
#print axioms square_exact
end Grid

