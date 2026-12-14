import Std
namespace FL

abbrev Seq := List Nat

def Rise (l : Nat) : Seq → Prop
  | [] => True
  | a::as => l ≤ a ∧ Rise a as

def Fits (l : Nat) : Seq → Seq → Prop
  | [], [] => True
  | u::us, a::as => l ≤ a ∧ a ≤ u ∧ Fits a us as
  | _, _ => False

def hits : Seq → Seq → Nat
  | u::us, a::as => (if a = u then 1 else 0) + hits us as
  | _, _ => 0

def zeros : Seq → Nat
  | [] => 0
  | a::as => (if a = 0 then 1 else 0) + zeros as

def cut : Seq → Seq → Seq
  | u::us, a::as => if a = u then as else a :: cut us as
  | _, _ => []

def place : Seq → Seq → Seq
  | [], _ => []
  | u::_, [] => [u]
  | u::us, a::as => if a < u then a :: place us as else u::a::as

theorem lower {p q : Nat} {u x : Seq} (h : Fits p u x) (le : q ≤ p) :
    Fits q u x := by
  cases u <;> cases x <;> simp [Fits] at *; exact ⟨Nat.le_trans le h.1,h.2⟩

theorem cut_ok {us xs : Seq} {p : Nat} (pos : Rise 1 us)
    (h : Fits p us xs) (t : 0 < hits us xs) :
    Fits p us (p :: cut us xs) ∧ place us (cut us xs) = xs ∧
    zeros (cut us xs) = zeros xs ∧ hits us.tail (cut us xs) + 1 = hits us xs := by
  induction us generalizing p xs with
  | nil => simp [hits] at t
  | cons u us ih =>
    cases xs with
    | nil => simp [Fits] at h
    | cons x xs =>
      simp only [Fits, Rise] at h pos
      rcases h with ⟨px,xu,h⟩
      rcases pos with ⟨hu,hu'⟩
      by_cases e : x = u
      · subst x
        have eq : place (u::us) xs = u::xs := by
          cases xs with
          | nil => rfl
          | cons a as =>
            cases us <;> simp only [Fits] at h
            simp [place, Nat.not_lt_of_le h.1]
        simp only [cut, if_true,eq,List.tail_cons,hits,zeros,
          if_neg (show u ≠ 0 by omega),Nat.zero_add]
        exact ⟨⟨Nat.le_refl _,px,lower h px⟩,trivial,trivial,by omega⟩
      · simp [hits,e] at t
        have hp : Rise 1 us := by
          cases us <;> simp [Rise] at *; exact ⟨by omega,hu'.2⟩
        have hx : x ≠ us.headD 0 := by
          cases us with
          | nil => simp [hits] at t
          | cons b bs => simp [Rise] at hu'; simp; omega
        obtain ⟨a,b,c,d⟩ := ih hp h t
        simp only [cut,if_neg e,place,if_pos (show x < u by omega),b,
          zeros,c,hits,List.tail_cons,Nat.zero_add]
        refine ⟨⟨Nat.le_refl _,by omega,lower a px⟩,trivial,trivial,?_⟩
        cases us with
        | nil => simp [hits] at t
        | cons v vs =>
          change x ≠ v at hx
          simp only [hits,if_neg hx,Nat.zero_add]
          exact d

theorem place_ok {us xs : Seq} {u p : Nat} (pu : p < u) (hu : Rise u us)
    (h : Fits p us xs) :
    Fits p (u::us) (place (u::us) xs) ∧ cut (u::us) (place (u::us) xs) = xs ∧
    zeros (place (u::us) xs) = zeros xs ∧
    hits (u::us) (place (u::us) xs) = hits us xs + 1 := by
  induction us generalizing p u xs with
  | nil =>
    cases xs with
    | cons => simp [Fits] at h
    | nil => simp [place,zeros,hits,cut,Fits,show u ≠ 0 by omega,Nat.le_of_lt pu]
  | cons v vs ih =>
    cases xs with
    | nil => simp [Fits] at h
    | cons x xs =>
      simp only [Fits] at h
      simp only [Rise] at hu
      by_cases e : x < u
      · have xv : x < v := by omega
        obtain ⟨a,b,c,d⟩ := ih xv hu.2 h.2.2
        rw [place,if_pos e,Fits,cut,if_neg (show x ≠ u by omega),b,
            zeros,c,hits,if_neg (show x ≠ u by omega),Nat.zero_add,d]
        simp [hits,show x ≠ v by omega,h.1,Nat.le_of_lt e,a,zeros]
      · rw [place,if_neg e,Fits,cut,if_pos rfl,zeros,hits]
        exact ⟨⟨Nat.le_of_lt pu,Nat.le_refl _,⟨by omega,h.2⟩⟩,rfl,
          by simp [show u ≠ 0 by omega],by simp [Nat.add_comm]⟩

def down (u x : Seq) : Seq := 0 :: cut u x
def up (u x : Seq) : Seq := place u x.tail

theorem down_ok {u x : Seq} (pos : Rise 1 u) (h : Fits 0 u x) (t : 0 < hits u x) :
    Fits 0 u (down u x) ∧ up u (down u x) = x ∧
    zeros (down u x) = zeros x + 1 ∧ hits u (down u x) + 1 = hits u x := by
  obtain ⟨a,b,c,d⟩ := cut_ok pos h t
  refine ⟨a,b,by simp [down,zeros,c,Nat.add_comm],?_⟩
  cases u with
  | nil => simp [hits] at t
  | cons v vs =>
    rw [Rise] at pos
    simp [down,hits,show 0 ≠ v by omega]
    exact d

theorem zero_free {p : Nat} {u x : Seq} (h : Fits p u x) (hp : 0 < p) :
    zeros x = 0 := by
  induction x generalizing p u with
  | nil => rfl
  | cons a xs ih =>
    cases u <;> simp only [Fits] at h
    simp [zeros, show a ≠ 0 by omega, ih h.2.2 (by omega)]

theorem up_ok {u x : Seq} (pos : Rise 1 u) (h : Fits 0 u x) (t : 0 < zeros x) :
    Fits 0 u (up u x) ∧ down u (up u x) = x ∧
    zeros (up u x) + 1 = zeros x ∧ hits u (up u x) = hits u x + 1 := by
  cases x with
  | nil => simp [zeros] at t
  | cons a xs =>
    cases u with
    | nil => simp [Fits] at h
    | cons v vs =>
      simp only [Fits] at h
      simp only [Rise] at pos
      have ha : a = 0 := by
        apply Classical.byContradiction; intro e
        simp [zeros,e,zero_free h.2.2 (by omega)] at t
      subst a
      obtain ⟨w,b,c,d⟩ := place_ok (show 0 < v by omega) pos.2 h.2.2
      refine ⟨w,congrArg (List.cons 0) b,?_,?_⟩
      · rw [up,List.tail_cons,c,zeros]; simp [Nat.add_comm]
      · rw [up,List.tail_cons,d,hits,if_neg (show 0 ≠ v by omega),Nat.zero_add]
end FL
