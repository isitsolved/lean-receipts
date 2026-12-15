import Perm
namespace LF
def checkAt (n : Nat) (b : Nat) : W → Prop
  | [] => True
  | a::s => (a < n → b < 2) ∧ checkAt n (if a=n then b+1 else b) s
def bound : W → W → Prop
  | [], [] => True
  | i::s, a::w => a ≤ i ∧ bound s w
  | _, _ => False
def inv (s w : W) := w ⊆ s ∧ bound s w ∧ ∀ i ∈ s, checkAt i 0 w
def up (n : Nat) (w : W) := w.map (max n)
def gap (m n : Nat) (w : W) := ∀ i ∈ w, i = m ∨ n ≤ i
def fork (m n : Nat) (b : Nat) : W → List W
  | [] => [[]]
  | a::s =>
    if a=n then
      (if b<2 then (fork m n b s).map (m::·) else []) ++
      (fork m n (b+1) s).map (n::·)
    else (fork m n b s).map (a::·)

variable {s w e : W} {m n a b : Nat}
theorem gap_cons : gap m n (a::w) ↔ (a=m ∨ n≤a) ∧ gap m n w := by simp [gap]
theorem fork_mem (mn : m<n) (ge : ∀ i ∈ e, n ≤ i) :
    w ∈ fork m n b e ↔ gap m n w ∧ up n w = e ∧ checkAt n b w := by
  induction e generalizing b w with
  | nil => cases w <;> simp [fork,gap,up,checkAt]
  | cons a e ih =>
    have na := ge a List.mem_cons_self
    have r := fun i h => ge i (List.mem_cons_of_mem _ h)
    cases w with
    | nil => simp [fork,up]; split <;> simp
    | cons x w =>
      have u : up n (x::w) = max n x :: up n w := rfl
      simp only [fork,gap_cons,u,List.cons.injEq,checkAt]
      by_cases an : a=n
      · subst a
        by_cases h : b<2 <;> simp [h,ih r] <;> grind
      · simp [an,ih r]; grind

theorem fork_unique (mn : m<n) (e : W) (b : Nat) : (fork m n b e).Nodup := by
  induction e generalizing b with
  | nil => simp [fork]
  | cons a e ih =>
    have h (x k : Nat) : ((fork m n k e).map (x::·)).Nodup :=
      unique_map (ih _) (by simp)
    rw [fork]; split
    · split
      · rw [List.nodup_append]
        refine ⟨h _ _,h _ _,?_⟩
        simp; omega
      · simpa using h n (b+1)
    · apply h

theorem low (hn : small n s) : ∀ i ∈ n::s, n ≤ i := by
  intro i h; rcases List.mem_cons.mp h with rfl|u
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (hn i u)
theorem inv_head (hn : small n s) (h : inv (n::s) w) : ∃ t, w=n::t := by
  cases w with
  | nil => exact False.elim h.2.1
  | cons a w =>
    have e := low hn a (h.1 List.mem_cons_self)
    have f : a ≤ n := (show a ≤ n ∧ bound s w from h.2.1).1
    exact ⟨w,by rw [Nat.le_antisymm f e]⟩

theorem check_low (ge : ∀ i ∈ w, n ≤ i) : checkAt n b w := by
  induction w generalizing b with
  | nil => trivial
  | cons a w ih => exact ⟨fun h => False.elim (Nat.not_lt.mpr (ge a List.mem_cons_self) h),
      ih (fun i h => ge i (List.mem_cons_of_mem _ h))⟩
theorem check_up (h : n<a) : checkAt a b (up n w) ↔ checkAt a b w := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih =>
    have t : max n i = a ↔ i = a := by omega
    simp only [up,List.map_cons,checkAt,t]
    rw [show max n i < a ↔ i < a by omega]
    exact and_congr_right (fun _ => ih)
theorem bound_up (ge : ∀ i ∈ s, n ≤ i) : bound s (up n w) ↔ bound s w := by
  induction s generalizing w with
  | nil => cases w <;> simp [up,bound]
  | cons a s ih =>
    cases w with
    | nil => simp [up,bound]
    | cons i w =>
      change (max n i ≤ a ∧ bound s (up n w)) ↔ (i ≤ a ∧ bound s w)
      simp [Nat.max_le,ge a List.mem_cons_self,ih (fun j u => ge j (List.mem_cons_of_mem _ u))]

theorem inv_rec (mn : m<n) (hn : small n s) :
    inv (m::n::s) (m::w) ↔ inv (n::s) (up n w) ∧ gap m n w ∧ checkAt n 0 w := by
  have hm : small m (n::s) := fun i h => Nat.lt_of_lt_of_le mn (low hn i h)
  constructor
  · rintro ⟨sub,bd,ch⟩
    have ss (i) (hi : i ∈ w) : i=m ∨ i ∈ n::s :=
      List.mem_cons.mp (sub (List.mem_cons_of_mem _ hi))
    refine ⟨⟨?_,(bound_up (low hn)).mpr (by simpa [bound] using bd),?_⟩,
      (fun i h => (ss i h).imp_right (low hn i)),?_⟩
    · intro i u
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp u
      rcases ss _ h with rfl|v
      · rw [Nat.max_eq_left (Nat.le_of_lt mn)]; simp
      · rw [Nat.max_eq_right (low hn _ v)]; exact v
    · intro i u
      rcases List.mem_cons.mp u with rfl|v
      · apply check_low; simp [up]; intros; omega
      · apply (check_up (hn i v)).mpr
        have mi := Nat.lt_trans mn (hn i v)
        simpa [checkAt, Nat.ne_of_lt mi] using ch i (by simp [v])
    · simpa [checkAt, Nat.ne_of_lt mn] using ch n (by simp)
  · rintro ⟨⟨sub,bd,ch⟩,g,k⟩
    refine ⟨?_,⟨Nat.le_refl _,(bound_up (low hn)).mp bd⟩,?_⟩
    · intro i u
      rcases List.mem_cons.mp u with rfl|v
      · simp
      rcases g _ v with rfl|h
      · simp
      exact List.mem_cons_of_mem _ (sub (List.mem_map.mpr ⟨i,v,Nat.max_eq_right h⟩))
    · intro i u
      rcases List.mem_cons.mp u with rfl|v
      · apply check_low; intro j u
        rcases List.mem_cons.mp u with rfl|l
        · exact Nat.le_refl _
        have := g j l; omega
      have mi := hm i v
      simp only [checkAt,if_neg (Nat.ne_of_lt mi)]
      refine ⟨fun _ => by decide,?_⟩
      rcases List.mem_cons.mp v with rfl|h
      · exact k
      · exact (check_up (hn i h)).mp (ch i (by simp [h]))
end LF
