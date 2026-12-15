import Pool
namespace LF
-- For an ascent a < b, no later c < a has a d > b after it.
def clean (a b : Nat) : W → Prop
  | [] => True
  | c::w => (c < a → hi w ≤ b) ∧ clean a b w

def legal (g : Nat) : W → Prop
  | [] => True
  | [_] => True
  | a::b::s => (a < b → g < b ∧ clean a b s) ∧ legal g (b::s)

def above (g : Nat) : W → Prop
  | [] => True
  | a::_ => g < a

def rmin : W → Nat
  | [] => 0
  | a::s => (if s.all (fun b => a < b) then 1 else 0) + rmin s

def rmax (d : Nat) : W → Nat
  | [] => 0
  | a::s => (if max d (hi s) < a then 1 else 0) + rmax d s

def lmin (w : W) := rmin w.reverse
def asc : W → Nat
  | [] => 0
  | [_] => 0
  | a::b::s => (if a < b then 1 else 0) + asc (b::s)

variable {s x y : W} {m : Nat}
theorem hi_app (x y : W) : hi (x++y) = max (hi x) (hi y) := by
  induction x <;> simp [hi, *] <;> omega
theorem hi_le (s : W) (a : Nat) : hi s ≤ a ↔ ∀ x ∈ s, x ≤ a := by
  induction s <;> simp [hi, Nat.max_le, *]
theorem hi_perm (e : x.Perm y) : hi x = hi y := by
  have t (a : Nat) : hi x ≤ a ↔ hi y ≤ a := by simp only [hi_le,e.mem_iff]
  exact Nat.le_antisymm ((t _).mpr (Nat.le_refl _)) ((t _).mp (Nat.le_refl _))
theorem high_strict (h : hi y ≤ m) (e : m ∉ y) (pm : 0 < m) : hi y < m := by
  cases y with
  | nil => exact pm
  | cons a y =>
    have u (v : W) (w : v ≠ []) : hi v ∈ v := by
      induction v with
      | nil => contradiction
      | cons a v ih =>
        rw [hi]
        by_cases b : hi v ≤ a
        · rw [Nat.max_eq_left b]; simp
        · rw [Nat.max_eq_right (by omega)]
          exact List.mem_cons_of_mem _ (ih (by intro t; subst v; simp [hi] at b))
    apply Nat.lt_of_le_of_ne h
    intro t; exact e (t ▸ u (a::y) (by simp))

theorem clean_cut (s y : W) (a b : Nat) (ma : m < a) (ab : a < b) :
    clean a b (s++m::y) ↔ clean a b s ∧ hi y ≤ b := by
  induction s with
  | nil =>
    simp only [List.nil_append,clean,ma,true_implies,true_and]
    have u (l : W) (t : hi l ≤ b) : clean a b l := by
      induction l with
      | nil => trivial
      | cons c l ih =>
        rw [hi] at t
        exact ⟨fun _ => by omega,ih (by omega)⟩
    exact ⟨And.left,fun t => ⟨t,u y t⟩⟩
  | cons c s ih =>
    rw [List.cons_append,clean,clean,hi_app,hi,ih]
    constructor
    · rintro ⟨u,v,w⟩; exact ⟨⟨fun h => by have := u h; omega,v⟩,w⟩
    · rintro ⟨⟨u,v⟩,w⟩; exact ⟨fun h => by have := u h; omega,v,w⟩

theorem legal_cut (g : Nat) (a : small m x) (b : small m y)
    (dis : ∀ i ∈ x, i ∉ y) :
    legal g (x++m::y) ↔ legal (max g (hi y)) x ∧ above g y ∧ legal g y := by
  have first : legal g (m::y) ↔ above g y ∧ legal g y := by
    cases y with
    | nil => simp [legal,above]
    | cons j y =>
      have c : clean m j y := by
        have v : small m y := fun i h => b i (by simp [h])
        clear b dis
        induction y with
        | nil => trivial
        | cons i l ih =>
          simp only [small,List.forall_mem_cons] at v
          exact ⟨fun t => by omega,ih v.2⟩
      simp [above,legal,c,b j (by simp)]
  induction x with
  | nil => simp [legal,first]
  | cons i x ih =>
    simp only [small,List.forall_mem_cons] at a
    simp only [List.forall_mem_cons] at dis
    have e := ih a.2 dis.2
    cases x with
    | nil => simp [legal,show ¬i < m by omega,first]
    | cons j x =>
      have neq := dis.2 j (by simp)
      rw [List.cons_append] at e
      rw [List.cons_append,List.cons_append,legal]
      simp only [e]
      conv => rhs; lhs; rw [legal]
      by_cases t : i < j
      · rw [clean_cut x y i j a.1 t]
        have w : hi y ≤ j ↔ hi y < j :=
          ⟨fun r => high_strict r neq (by omega),Nat.le_of_lt⟩
        simp only [t,true_implies,w,Nat.max_lt]
        grind
      · simp [t]

theorem rmin_cut (a : small m x) (b : small m y) :
    rmin (x++m::y) = rmin y + 1 := by
  induction x with
  | nil =>
    have t : y.all (fun i => m < i) = true := List.all_eq_true.mpr (by simpa [small] using b)
    rw [List.nil_append,rmin,if_pos t]; omega
  | cons i x ih =>
    simp only [small,List.forall_mem_cons] at a
    have t : ¬ (x++m::y).all (fun j => i < j) = true := by
      intro h; have u := List.all_eq_true.mp h m (by simp)
      simp at u; omega
    rw [List.cons_append,rmin,if_neg t,ih a.2]; omega

theorem lmin_cut (a : small m x) (b : small m y) :
    lmin (x++m::y) = lmin x + 1 := by
  have u : small m y.reverse := by simpa [small] using b
  have v : small m x.reverse := by simpa [small] using a
  simpa [lmin] using rmin_cut u v

theorem asc_cut (a : small m x) (b : small m y) :
    asc (x++m::y) = asc x + asc y + (if y=[] then 0 else 1) := by
  induction x with
  | nil =>
    cases y with
    | nil => rfl
    | cons j y => simp [asc,b j (by simp)]; omega
  | cons i x ih =>
    simp only [small,List.forall_mem_cons] at a
    have h := ih a.2
    cases x with
    | nil => simp only [List.cons_append,List.nil_append,asc,if_neg (show ¬i < m by omega)] at *; omega
    | cons j xs => rw [List.cons_append] at h; rw [List.cons_append,List.cons_append,asc,h,asc]; omega

theorem rmax_cut (d : Nat) (a : small m x) :
    rmax d (x++m::y) =
    rmax (max d (hi y)) x + rmax d y + (if max d (hi y) < m then 1 else 0) := by
  induction x with
  | nil => simp [rmax]; omega
  | cons i x ih =>
    simp only [small,List.forall_mem_cons] at a
    rw [List.cons_append,rmax,ih a.2, rmax,hi_app,hi]
    split <;> split <;> split <;> omega
end LF
