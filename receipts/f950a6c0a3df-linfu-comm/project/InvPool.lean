import Fork
namespace LF
def kids (m n : Nat) (e : W) := (fork m n 0 e).map (m::·)
def ipool : W → List W
  | [] => [[]]
  | [m] => [[m]]
  | m::n::s => (ipool (n::s)).flatMap (kids m n)

variable {s w e : W} {m n : Nat}
theorem kids_back (mn : m<n) (hn : small n s) (h : inv (n::s) e)
    (u : w ∈ kids m n e) : up n w.tail = e := by
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp u
  exact ((fork_mem mn (fun i a => low hn i (h.1 a))).mp t).2.1
theorem ipool_ok (hs : good s) :
    (ipool s).Nodup ∧ ∀ w, w ∈ ipool s ↔ inv s w := by
  induction s with
  | nil =>
    constructor
    · simp [ipool]
    · intro w; cases w <;> simp [ipool,inv,bound]
  | cons m s ih =>
    obtain ⟨hm,h⟩ := List.pairwise_cons.mp hs
    cases s with
    | nil =>
      refine ⟨by simp [ipool],?_⟩
      intro w; simp only [ipool,List.mem_singleton]
      constructor
      · rintro rfl; simp [inv,bound,checkAt]
      · intro a
        obtain ⟨w,rfl⟩ := inv_head hm a
        cases w
        · rfl
        · simp [inv,bound] at a
    | cons n s =>
      obtain ⟨nd,ok⟩ := ih h
      have mn := hm n List.mem_cons_self
      have hn : small n s := (List.pairwise_cons.mp h).1
      rw [ipool]
      constructor
      · apply unique_flat nd
        · intros; exact unique_map (fork_unique mn _ _) (by simp)
        · intro a ha b hb y u v
          exact (kids_back mn hn ((ok a).mp ha) u).symm.trans
            (kids_back mn hn ((ok b).mp hb) v)
      · intro w; rw [List.mem_flatMap]
        constructor
        · rintro ⟨e,he,u⟩
          obtain ⟨y,t,rfl⟩ := List.mem_map.mp u
          have a := (ok _).mp he
          obtain ⟨g,p,c⟩ := (fork_mem mn (fun i h => low hn i (a.1 h))).mp t
          exact (inv_rec mn hn).mpr ⟨p.symm ▸ a,g,c⟩
        · intro u
          obtain ⟨y,rfl⟩ := inv_head hm u
          obtain ⟨a,g,c⟩ := (inv_rec mn hn).mp u
          exact ⟨_,(ok _).mpr a,List.mem_map.mpr ⟨y,
            (fork_mem mn (fun i h => low hn i (a.1 h))).mpr ⟨g,rfl,c⟩,rfl⟩⟩

open Classical
noncomputable section
def bonus (n : Nat) : W → Nat
 | [] => 0
 | i::s => (if i=n ∧ small n s then 1 else 0) + bonus n s
def highR (n : Nat) : W → Nat
 | [] => 0
 | i::s => (if n<i ∧ small i s then 1 else 0) + highR n s

theorem rmin_cons (a : Nat) (s : W) :
    rmin (a::s) = (if small a s then 1 else 0) + rmin s := by
  simp [rmin,List.all_eq_true,small]; grind
theorem rec_split (ge : ∀ i ∈ w, n ≤ i) :
    rmin w = bonus n w + highR n w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [rmin_cons,bonus,highR,ih (fun j u => ge j (List.mem_cons_of_mem _ u))]
    have := ge i List.mem_cons_self
    grind
theorem bonus_eq (ge : ∀ i ∈ w, n ≤ i) :
    bonus n w = if n ∈ w then 1 else 0 := by
  induction w with
  | nil => simp [bonus]
  | cons i w ih =>
    have u := fun j h => ge j (List.mem_cons_of_mem _ h)
    have a : small n w ↔ n ∉ w := by
      constructor
      · exact fun h k => Nat.lt_irrefl _ (h _ k)
      · intro h j hj; have := u j hj; have : n ≠ j := by grind
        omega
    simp only [bonus,ih u,a,List.mem_cons]; grind
theorem high_gap (mn : m<n) (g : gap m n w) :
    highR m w = bonus n w + highR n (up n w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨a,b⟩ := gap_cons.mp g
    have e : (n < max n i ∧ small (max n i) (up n w)) ↔ n < i ∧ small i w := by
      by_cases h : n < i
      · simp [Nat.max_eq_right (Nat.le_of_lt h), h, small,up]; grind
      · simp [Nat.max_eq_left (Nat.le_of_not_gt h),h]
    have j : (i=n ∧ small n w) ↔ (i=n ∧ small i w) := by grind
    simp only [highR,bonus,show up n (i::w) = max n i :: up n w from rfl,highR,e,j,ih b]
    grind
theorem rmin_up (mn : m<n) (g : gap m n w) (pres : n ∈ up n w) :
    rmin (m::w) = rmin (up n w) + bonus n w := by
  have a : ∀ i ∈ m::w, m ≤ i := by
    intro i u; rcases List.mem_cons.mp u with rfl|v
    · exact Nat.le_refl _
    have := g i v; omega
  have b : ∀ i ∈ up n w, n ≤ i := by simp [up]; intros; omega
  rw [rec_split a,bonus_eq a,if_pos List.mem_cons_self,highR,if_neg (by omega),
    high_gap mn g,rec_split b,bonus_eq b,if_pos pres]
  omega
end
end LF
