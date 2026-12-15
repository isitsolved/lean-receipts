import Branch
namespace LF
open Classical
noncomputable section
def hits : W → W → W
 | i::s, a::w => if i=a then i :: hits s w else hits s w
 | _,_ => []
def absent (s w : W) := s.filter (fun i => !(w.contains i))
def filled (c : Nat) (s w : W) := ∀ i ∈ s, i ≤ c → i ∈ w
def iw (v : Params) (s : W) (f : Mark) (w : W) : Rat :=
  if filled v.c s w then
    f (hi (hits s w)) * v.x ^ (hits s w).length * v.z ^ rmin w * v.t ^ ((absent s w).length+1)
  else 0
def it (v : Params) (m : Nat) (s : W) :=
  tally v.z (ipool (m::s)) (iw v (m::s)) (List.count m)

variable {s w e : W} {m n : Nat}
theorem bound_len (h : bound s w) : w.length = s.length := by
  induction s generalizing w with
  | nil => cases w <;> simp_all [bound]
  | cons i s ih =>
    cases w with
    | nil => contradiction
    | cons a w => simp [ih (show a ≤ i ∧ bound s w from h).2]
theorem it_rows (v : Params) (hs : good (m::s)) : Rows v.z (m::s).length (it v m s) := by
  apply tally_rows
  intro a ha
  rw [← bound_len (((ipool_ok hs).2 _).mp ha).2.1]
  exact List.count_le_length

theorem hits_sub (s w : W) : hits s w ⊆ s := by
  induction s generalizing w with
  | nil => cases w <;> simp [hits]
  | cons i s ih =>
    cases w with
    | nil => simp [hits]
    | cons a w =>
      rw [hits]; split
      · exact List.cons_subset_cons _ (ih _)
      · exact List.subset_cons_of_subset _ (ih _)
theorem hits_up (h : small n s) : hits s (up n w) = hits s w := by
  induction s generalizing w with
  | nil => rfl
  | cons i s ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      have := h i List.mem_cons_self
      have u := ih (w:=w) (fun j u => h j (List.mem_cons_of_mem _ u))
      rw [show up n (a::w) = max n a :: up n w from rfl,hits,hits,u]
      split <;> split <;> first | rfl | omega

theorem mark_hi (h : small n s) (mn : m<n) (f : Mark) :
    f (hi (m::hits s w)) = reset m n f (hi (n::hits s w)) := by
  by_cases a : hi (hits s w) ≤ n
  · have u : hits s w = [] := by
      cases eq : hits s w with
      | nil => rfl
      | cons i l =>
        have b := h i (hits_sub s w (show i ∈ hits s w by simp [eq]))
        rw [eq,hi] at a; omega
    simp [u,hi,reset]
  · simp [hi,reset,Nat.max_eq_right (show m ≤ hi (hits s w) by omega),
      Nat.max_eq_right (show n ≤ hi (hits s w) by omega),show hi (hits s w) ≠ n by omega]

theorem upper_mem (h : n < m) : m ∈ up n w ↔ m ∈ w := by
  simp [up]; constructor
  · rintro ⟨i,u,v⟩; have : i=m := by omega
    rwa [← this]
  · exact fun a => ⟨m,a,Nat.max_eq_right (Nat.le_of_lt h)⟩
theorem abs_up (mn : m<n) (h : small n s) : absent s (m::w) = absent s (up n w) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have u := h i List.mem_cons_self
    have e := ih (fun j v => h _ (List.mem_cons_of_mem _ v))
    unfold absent at *
    rw [List.filter_cons,List.filter_cons,e]; simp [upper_mem u,show i≠m by omega]
theorem fill_up (mn : m<n) (h : small n s) (c : Nat) :
    filled c s (m::w) ↔ filled c s (up n w) := by
  unfold filled
  apply forall_congr'; intro i
  apply forall_congr'; intro u
  have a := h i u
  simp [upper_mem a,show i≠m by omega]

theorem iw_rec (v : Params) (f : Mark) (mn : m<n) (hn : small n s)
    (g : gap m n w) (a : Nat) (ha : a=m ∨ a=n) :
    iw v (m::n::s) f (m::a::w) =
      (if a=n then v.x * iw v (n::s) f (up n (a::w))
       else iw v (n::s) (reset m n f) (up n (a::w))) *
      (if n ∈ a::w then 1 else gate v.c n v.t) * v.z ^ bonus n (a::w) := by
  have p : up n (a::w) = n::up n w := by
    change max n a :: up n w = _
    rw [Nat.max_eq_left (by omega)]
  have b := rmin_up mn (gap_cons.mpr (show (a=m ∨ n≤a) ∧ gap m n w from ⟨by omega,g⟩))
    (by simp [p])
  have q : filled v.c (m::n::s) (m::a::w) ↔
      (n ≤ v.c → n ∈ a::w) ∧ filled v.c (n::s) (up n (a::w)) := by
    have r (c i : Nat) (l y : W) : filled c (i::l) y ↔
        (i ≤ c → i ∈ y) ∧ filled c l y := by simp [filled]
    rw [r,r,r _ n s (up _ _),fill_up mn hn]
    simp [p,Nat.ne_of_gt mn]
  have u : absent (m::n::s) (m::a::w) =
      if n ∈ a::w then absent (n::s) (up n (a::w)) else n::absent (n::s) (up n (a::w)) := by
    have r := abs_up (w:=a::w) mn hn
    unfold absent at *
    simp [List.filter_cons,Nat.ne_of_gt mn,p] at *
    grind
  have d : hits (n::s) (up n (a::w)) = n::hits s w := by simp [p,hits,hits_up hn]
  unfold iw
  simp only [q,u,b,d,power_add]
  have y := mark_hi (w:=w) hn mn f
  rcases ha with h|h <;> subst a
  · simp only [hits,if_neg (Nat.ne_of_gt mn),if_neg (Nat.ne_of_lt mn),gate]
    simp only [if_true,y]
    by_cases h : n ∈ m::w <;> simp only [h,if_true,if_false,List.length_cons,Rat.pow_succ]
      <;> grind
  · simp only [hits,if_pos List.mem_cons_self,List.length_cons,Rat.pow_succ]
    simp only [if_true,hi,List.length_cons,Rat.pow_succ,
      Nat.max_eq_right (show m ≤ max n (hi (hits s w)) by omega)]
    grind
end
end LF
