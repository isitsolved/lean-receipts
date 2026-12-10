import HeZhang.Budget

namespace HeZhang.FacialMap

/-- Walk using vertices outside a deleted list. -/
inductive Reach {V : Type} (adj : V → V → Prop) (deleted : List V) (u : V) : V → Prop
| start : u ∉ deleted → Reach adj deleted u u
| step : Reach adj deleted u x → adj x y → y ∉ deleted → Reach adj deleted u y

def darts {V : Type} (f : List V) : List (V × V) :=
  f.zip (f.rotateLeft 1)

/-- Oriented boundary lists, with the outer face included. The dart permutation
counts every ordered incidence exactly once. The last equality is twice Euler's
sphere formula, written without natural subtraction. -/
structure Map (n : Nat) where
  neighbors : Fin n → List (Fin n)
  simple : ∀ v, (neighbors v).Nodup ∧ v ∉ neighbors v
  symmetric : ∀ u v, v ∈ neighbors u → u ∈ neighbors v
  cubic : ∀ v, (neighbors v).length = 3
  order : 4 ≤ n
  connected : ∀ (s : List (Fin n)), s.length ≤ 2 → ∀ u v, u ∉ s → v ∉ s →
    Reach (fun x y => y ∈ neighbors x) s u v
  faces : List (List (Fin n))
  facial : ∀ f ∈ faces, f.Nodup ∧ (f.length = 4 ∨ f.length = 6)
  embedding : (faces.flatMap darts).Perm
    ((List.finRange n).flatMap fun v => (neighbors v).map (v, ·))
  sphere : 2*n + 2*faces.length = (faces.flatMap darts).length + 4

theorem darts_length {V : Type} (f : List V) : (darts f).length = f.length := by
  by_cases h : f.length ≤ 1 <;> simp [darts, List.rotateLeft, h] <;> omega

private theorem cubic_count {n} (G : Map n) (vs : List (Fin n)) :
    (vs.flatMap fun v => (G.neighbors v).map (v, ·)).length = 3*vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih, G.cubic, Nat.mul_add, Nat.add_comm]

theorem dart_count {n} (G : Map n) : (G.faces.flatMap darts).length = 3*n := by
  rw [G.embedding.length_eq, cubic_count]
  simp

def squares {V : Type} (fs : List (List V)) := fs.countP (fun f => f.length == 4)

theorem boundary_count {V : Type} (fs : List (List V))
    (h : ∀ f ∈ fs, f.length = 4 ∨ f.length = 6) :
    (fs.flatMap darts).length + 2*squares fs = 6*fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have tail := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    rcases h f (by simp) with hf | hf <;>
      simp [squares, hf, darts_length, List.countP_cons] at * <;> omega

theorem six_squares {n} (G : Map n) : squares G.faces = 6 := by
  have h := boundary_count G.faces (fun f hf => (G.facial f hf).2)
  have := G.sphere
  have := dart_count G
  omega

/-- Pair smaller vertex first, so both orientations refer to one edge. -/
def edge {n} (x y : Fin n) := if x ≤ y then (x,y) else (y,x)

structure Perfect {n} (G : Map n) where
  mate : Fin n → Fin n
  invol : ∀ x, mate (mate x) = x
  adjacent : ∀ x, mate x ∈ G.neighbors x

def alternating {n} {G : Map n} (M : Perfect G) (face : List (Fin n)) : Prop :=
  ∀ x ∈ face, ∃ d ∈ darts face, (d.1 = x ∧ d.2 = M.mate x) ∨ (d.2 = x ∧ d.1 = M.mate x)

def forcing {n} (G : Map n) (s : List (Fin n × Fin n)) : Prop :=
  ∀ M N : Perfect G, (∀ x, edge x (M.mate x) ∈ s → N.mate x = M.mate x) →
    ∀ x, N.mate x = M.mate x

def cfSize {n} (G : Map n) (k : Nat) : Prop :=
  ∃ s : List (Fin n × Fin n), s.Nodup ∧ s.length = k ∧
    (∀ e ∈ s, e.1 < e.2 ∧ e.2 ∈ G.neighbors e.1) ∧ forcing G s

def faceSize {n} (G : Map n) (disjoint : Bool) (k : Nat) : Prop :=
  ∃ (M : Perfect G) (fs : List (List (Fin n))), fs.Nodup ∧ fs.length = k ∧
    (∀ f ∈ fs, f ∈ G.faces ∧ alternating M f) ∧
    (disjoint = true → fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g))

def leastSize (P : Nat → Prop) (a : Nat) := P a ∧ ∀ k, P k → a ≤ k
def greatestSize (P : Nat → Prop) (a : Nat) := P a ∧ ∀ k, P k → k ≤ a

/-- Specification only. Attainment of all three extrema is part of the goal. -/
def AllClasses : Prop := ∀ n (G : Map n), ∃ cf clar fries,
  leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
  greatestSize (faceSize G false) fries ∧ cf = clar + fries

end HeZhang.FacialMap

#print axioms HeZhang.FacialMap.dart_count
#print axioms HeZhang.FacialMap.six_squares
