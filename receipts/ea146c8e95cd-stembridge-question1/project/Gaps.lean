import Liao
namespace Orbit
open Cho
set_option linter.unusedVariables false
abbrev Ns := List Nat
def blockD (t p q : Nat) : Nat → List Int
 | 0 => [e q p]
 | a+1 => (if p<t then 0 else 1) :: (List.replicate a 0 ++ [e q t])
def profile (t p z : Nat) : Ns → Ns → List Int
 | [],[g] => blockD t p z g
 | x::xs,g::gs => blockD t p x g ++ profile t x z xs gs
 | _,_ => []

def rollPair (a : Nat) : Nat → Nat × Nat
 | 0 => (0,a)
 | b+1 => (a+1,b)
def undoPair : Nat → Nat → Nat × Nat
 | 0,b => (b,0)
 | a+1,b => (a,b+1)

theorem zerosAppend (a : Nat) (l : List Int) : List.replicate a 0 ++ 0 :: l = 0 :: (List.replicate a 0 ++ l) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ,List.cons_append,ih,List.cons_append]
theorem pivot (p t q a b : Nat) (u : p ≠ t) (v : q ≠ t) :
    blockD t p t a ++ blockD t t q b =
    blockD (t+1) p t (rollPair a b).1 ++ blockD (t+1) t q (rollPair a b).2 := by
  cases a <;> cases b with
  | zero =>
    simp [blockD,e,rollPair,zerosAppend]
    all_goals grind
  | succ b =>
    cases b <;> simp [blockD,e,rollPair,List.replicate_succ,zerosAppend]
    all_goals grind

def slide (op : Nat → Nat → Nat × Nat) (t : Nat) : Ns → Ns → Ns
 | x::xs,a::b::l => if x=t then (op a b).1 :: (op a b).2 :: l else a :: slide op t xs (b::l)
 | _,g => g
theorem slide_rev (op inv : Nat → Nat → Nat × Nat)
    (h : ∀ a b, inv (op a b).1 (op a b).2=(a,b)) (t : Nat) (xs g : Ns) :
    slide inv t xs (slide op t xs g) = g ∧ (slide op t xs g).length=g.length := by
  induction xs generalizing g with
  | nil => simp [slide]
  | cons x xs ih =>
    match g with
    | [] | [_] => simp [slide]
    | a::b::l =>
      by_cases eq : x=t
      · simp [slide,eq,h]
      · obtain ⟨u,v⟩ := ih (b::l)
        rw [slide,if_neg eq]
        generalize slide op t xs (b::l)=w at u v ⊢
        cases w with
        | nil => simp at v
        | cons j w => simp [slide,eq,u,v]
theorem slide_sum (t : Nat) (xs g : Ns) :
    (slide rollPair t xs g).sum=g.sum := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    match g with
    | [] | [_] => simp [slide]
    | a::b::l =>
      rw [slide]; split
      · cases b <;> simp [rollPair] <;> omega
      · rw [List.sum_cons,ih]; rfl
def Gaps (k m : Nat) := {g : Ns // g.length=k+1 ∧ g.sum=m}
def glide (t : Nat) (xs : Ns) (m d : Nat) : Iso (Gaps d m) (Gaps d m) :=
  let f := slide_rev rollPair undoPair (by intro a b; cases b <;> rfl) t xs
  let g := slide_rev undoPair rollPair (by intro a b; cases a <;> rfl) t xs
  ⟨fun x => ⟨_,(f x.val).2.trans x.property.1,(slide_sum _ _ _).trans x.property.2⟩,
   fun x => ⟨_,(g x.val).2.trans x.property.1,by
     have h := slide_sum t xs (slide undoPair t xs x.val)
     rw [(g x.val).1] at h; exact h.symm.trans x.property.2⟩,
   fun x => Subtype.ext (f _).1,fun x => Subtype.ext (g _).1⟩
theorem unchanged {p t q : Nat} (a : Nat) (u : p ≠ t) (v : q ≠ t) :
    blockD t p q a = blockD (t+1) p q a := by
  cases a <;> simp [blockD,e]; grind
theorem noSlide {xs : Ns} {p t z : Nat} (g : Ns)
    (u : p ≠ t) (v : z ≠ t) (h : t ∉ xs) :
    profile t p z xs g = profile (t+1) p z xs g := by
  induction xs generalizing p g with
  | nil =>
    match g with
    | [a] => exact unchanged a u v
    | [] | _::_::_ => rfl
  | cons x xs ih =>
    simp at h
    cases g with
    | nil => rfl
    | cons a g =>
      rw [profile,profile,unchanged a u (Ne.symm h.1),ih g (Ne.symm h.1) h.2]
theorem slide_prof {xs : Ns} {p t z : Nat} (g : Ns)
    (u : p ≠ t) (v : z ≠ t) (nd : xs.Nodup) (len : g.length=xs.length+1) :
    profile t p z xs g = profile (t+1) p z xs (slide rollPair t xs g) := by
  induction xs generalizing p g with
  | nil => exact noSlide g u v (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    match g with
    | [] | [_] => simp at len
    | a::b::l =>
      rw [slide]
      split
      · rename_i h; subst x
        cases xs with
        | nil =>
          have hl : l=[] := by simpa using len
          subst l; exact pivot p t z a b u v
        | cons y ys =>
          have q : y ≠ t := fun h => nd.1 (by simp [h])
          have r : t ∉ ys := fun h => nd.1 (by simp [h])
          simp only [profile,← List.append_assoc,pivot p t y a b u q,noSlide l q v r]
      · rename_i h
        rw [profile,profile,unchanged a u h,ih (b::l) h nd.2 (by simpa using len)]
def sweep (xs : Ns) (m d t : Nat) : Nat → Iso (Gaps d m) (Gaps d m)
  | 0 => .same _
  | k+1 => (sweep xs m d t k).thenI (glide (t+k) xs m d)
theorem sweep_prof (xs : Ns) (nd : xs.Nodup) (m d t k z : Nat) (hl : xs.length=d) (ht : 0<t) (hz : t+k≤z)
    (g : Gaps d m) :
    profile t 0 z xs g.val = profile (t+k) 0 z xs ((sweep xs m d t k).f g).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih (by omega)]
    exact slide_prof _ (by omega) (by omega) nd (by rw [hl]; exact ((sweep xs m d t k).f g).property.1)
end Orbit
