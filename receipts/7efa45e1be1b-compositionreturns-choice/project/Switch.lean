import Contact
namespace FL

def times (f : Seq → Seq) : Nat → Seq → Seq
  | 0, x => x
  | n+1, x => f (times f n x)

theorem shift (A B : Seq → Nat) (f g : Seq → Seq) (ok : Seq → Prop)
    (step : ∀ {x}, ok x → 0 < A x →
        ok (f x) ∧ g (f x) = x ∧ B (f x) = B x + 1 ∧ A (f x) + 1 = A x)
    {x : Seq} (h : ok x) (k : Nat) (hk : k ≤ A x) :
    ok (times f k x) ∧ times g k (times f k x) = x ∧
    B (times f k x) = B x + k ∧ A (times f k x) + k = A x := by
  have commute (n : Nat) (y : Seq) : times g (n+1) y = times g n (g y) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg g ih
  induction k with
  | zero => exact ⟨h,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih (by omega)
    obtain ⟨w,r,s,t⟩ := step a (by omega)
    rw [times,commute,r]
    exact ⟨w,b,by omega,by omega⟩

def exchange (u x : Seq) : Seq :=
  if zeros x < hits u x then times (down u) (hits u x - zeros x) x
  else times (up u) (zeros x - hits u x) x

theorem exchange_ok {u x : Seq} (hr : Rise 1 u) (hf : Fits 0 u x) :
    Fits 0 u (exchange u x) ∧ exchange u (exchange u x) = x ∧
    zeros (exchange u x) = hits u x ∧ hits u (exchange u x) = zeros x := by
  by_cases lt : zeros x < hits u x
  · have eq : exchange u x = times (down u) (hits u x - zeros x) x := if_pos lt
    obtain ⟨a,b,c,d⟩ := shift (hits u) zeros (down u) (up u) (Fits 0 u)
      (fun h t => down_ok hr h t) hf (hits u x - zeros x) (by omega)
    rw [← eq] at a b c d
    refine ⟨a,?_,by omega,by omega⟩
    rw [exchange,if_neg (by omega),show zeros (exchange u x) - hits u (exchange u x) =
      hits u x - zeros x by omega]
    exact b
  · by_cases eq : zeros x = hits u x
    · have e : exchange u x = x := by simp [exchange,eq,times]
      rw [e,e]
      exact ⟨hf,rfl,eq,eq.symm⟩
    have e : exchange u x = times (up u) (zeros x - hits u x) x := if_neg lt
    obtain ⟨a,b,c,d⟩ := shift zeros (hits u) (up u) (down u) (Fits 0 u)
      (fun h t => by
        obtain ⟨w,r,s,v⟩ := up_ok hr h t
        exact ⟨w,r,v,s⟩) hf (zeros x - hits u x) (by omega)
    rw [← e] at a b c d
    refine ⟨a,?_,by omega,by omega⟩
    rw [exchange,if_pos (by omega),show hits u (exchange u x) - zeros (exchange u x) =
      zeros x - hits u x by omega]
    exact b

def reflect : Seq → Seq → Seq
  | [], _ => []
  | 0::us, x => 0 :: reflect us x.tail
  | (a+1)::us, x => exchange ((a+1)::us) x

theorem reflect_ok {u x : Seq} (hr : Rise 0 u) (hf : Fits 0 u x) :
    Fits 0 u (reflect u x) ∧ reflect u (reflect u x) = x ∧
    zeros (reflect u x) = hits u x ∧ hits u (reflect u x) = zeros x := by
  induction u generalizing x with
  | nil => cases x <;> simp [Fits,reflect,zeros,hits] at *
  | cons u us ih =>
    cases u with
    | succ u => exact exchange_ok (by simp [Rise] at hr ⊢; exact hr) hf
    | zero =>
      cases x with
      | nil => simp [Fits] at hf
      | cons a xs =>
        simp [Fits] at hf
        obtain ⟨rfl,h⟩ := hf
        obtain ⟨a,b,c,d⟩ := ih (by simp [Rise] at hr; exact hr) h
        simp [reflect,Fits,a,b,zeros,hits,c,d]
end FL
