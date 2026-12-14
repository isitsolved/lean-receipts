import Times
set_option autoImplicit false
namespace Wave
open Shape

/-- Subset sums of 3,5,...,2m+1. -/
def sums : Nat → Nat → Prop
  | 0,t => t = 0
  | m+1,t => sums m t ∨ (2*m+3 ≤ t ∧ sums m (t-(2*m+3)))

theorem grows {m n t} (h : m ≤ n) (s : sums m t) : sums n t := by
  induction h with
  | refl => exact s
  | step _ ih => rw [sums]; exact .inl ih

theorem internal (s : Shape) : sums (s.size-1) s.wait := by
  induction s with
  | tip => simp [size,wait,sums]
  | cat a b i j =>
    simp only [size,wait]
    rcases Nat.le_total a.wait b.wait with d|d
    · rw [show max a.wait b.wait=b.wait by omega]; exact grows (by omega) j
    · rw [show max a.wait b.wait=a.wait by omega]; exact grows (by omega) i
  | node a b i j =>
    have := a.pos; have := b.pos
    simp only [size,wait]
    rw [show a.size+b.size-1=(a.size+b.size-2)+1 by omega,sums]
    refine Or.inr ⟨by omega,?_⟩
    rw [show max a.wait b.wait + (2*(a.size+b.size)-1) - (2*(a.size+b.size-2)+3) =
       max a.wait b.wait by omega]
    rcases Nat.le_total a.wait b.wait with d|d
    · rw [show max a.wait b.wait=b.wait by omega]; exact grows (by omega) j
    · rw [show max a.wait b.wait=a.wait by omega]; exact grows (by omega) i

theorem realize {m t} (s : sums m t) : ∃ A : Shape, A.size=m+1 ∧ A.wait=t := by
  induction m generalizing t with
  | zero => exact ⟨tip,rfl,(show t=0 from s).symm⟩
  | succ m ih =>
    rw [sums] at s
    rcases s with h|⟨h,j⟩
    · obtain ⟨a,u,v⟩ := ih h
      exact ⟨Shape.cat a tip,by simp [size,u],by simp [wait,v]⟩
    · obtain ⟨a,u,v⟩ := ih j
      refine ⟨node a tip,by simp [size,u],?_⟩
      simp only [wait,size]; omega

def Attain (n t : Nat) := ∃ a b : Shape, ∃ d : Bool, (node a b).size=n ∧
  Exact 0 ((node a b).hi 0) (board d a b 0) t

theorem spectrum (m t : Nat) :
    Attain (m+2) t ↔ 2*m+3 ≤ t ∧ sums m (t-(2*m+3)) := by
  constructor
  · rintro ⟨a,b,d,f,h⟩
    have e := parallel d a b 0
    have v := e.2 _ h.1
    have u := h.2 _ e.1
    have := a.pos; have := b.pos
    simp only [size,wait] at f u v
    refine ⟨by omega,?_⟩
    rw [show t-(2*m+3)=max a.wait b.wait by omega]
    rcases Nat.le_total a.wait b.wait with g|g
    · rw [show max a.wait b.wait=b.wait by omega]; exact grows (by omega) (internal b)
    · rw [show max a.wait b.wait=a.wait by omega]; exact grows (by omega) (internal a)
  · rintro ⟨h,g⟩
    obtain ⟨a,x,y⟩ := realize g
    refine ⟨a,tip,true,by simp [size,x],?_⟩
    have z := parallel true a tip 0
    rwa [show (node a tip).wait=t by simp only [wait,size]; omega] at z

def total (m : Nat) := m*(m+2)
theorem totStep (m : Nat) : total (m+1) = total m + (2*m+3) := by
  unfold total
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_two]; omega

theorem cap {m t} (h : sums m t) : t ≤ total m := by
  induction m generalizing t with
  | zero => simp [sums] at h; omega
  | succ m ih =>
    rw [totStep]; rw [sums] at h
    rcases h with p | ⟨_,p⟩ <;> have := ih p <;> omega

theorem mirror {m t} (h : sums m t) : sums m (total m-t) := by
  induction m generalizing t with
  | zero => simp [sums,total]
  | succ m ih =>
    rw [totStep,sums]; rw [sums] at h
    rcases h with p | ⟨q,p⟩
    · have := cap p
      refine Or.inr ⟨by omega,?_⟩
      rw [show total m+(2*m+3)-t-(2*m+3)=total m-t by omega]
      exact ih p
    · rw [show total m+(2*m+3)-t=total m-(t-(2*m+3)) by omega]
      exact Or.inl (ih p)

def gap (t : Nat) := t=1 ∨ t=2 ∨ t=4 ∨ t=6
theorem avoids {m t} (s : sums m t) : ¬gap t := by
  induction m generalizing t with
  | zero => simp [sums] at s; unfold gap; omega
  | succ m ih =>
    rw [sums] at s
    rcases s with p|⟨q,p⟩
    · exact ih p
    · have := cap p
      match m with
      | 0 => simp [total] at this; unfold gap; omega
      | 1 => have u := ih p; unfold gap at *; omega
      | n+2 => unfold gap; omega

def testSum : Nat → Nat → Bool
  | 0,t => t == 0
  | m+1,t => testSum m t || (decide (2*m+3 ≤ t) && testSum m (t-(2*m+3)))

theorem testSum_spec (m t) : testSum m t = true ↔ sums m t := by
  induction m generalizing t with
  | zero => simp [testSum,sums]
  | succ m ih => simp [testSum,sums,ih]

instance (t : Nat) : Decidable (gap t) := by unfold gap; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem base : ∀ t : Fin 49, ¬gap t.val → ¬gap (48-t.val) → testSum 6 t.val = true := by
  decide

theorem overlap (m : Nat) (h : 6 ≤ m) : 2*m+3+13 ≤ total m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => decide
  | succ k ih => rw [← Nat.add_assoc,totStep]; omega

theorem gaps (m t : Nat) (h : 6 ≤ m) :
    sums m t ↔ t ≤ total m ∧ ¬gap t ∧ ¬gap (total m-t) := by
  refine ⟨fun s => ⟨cap s,avoids s,avoids (mirror s)⟩,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k generalizing t with
  | zero =>
    rintro ⟨ht,d,e⟩
    apply (testSum_spec 6 t).mp
    exact base ⟨t,by change t ≤ 48 at ht; omega⟩ d e
  | succ k ih =>
    let n := 6+k
    have l : 6 ≤ n := by unfold n;omega
    rw [← Nat.add_assoc,totStep,sums]
    rintro ⟨ht,d,e⟩
    have := overlap n l
    have same : total n = total (6+k) := rfl
    by_cases q : t+7 ≤ total n
    · exact Or.inl (ih t ⟨by omega,d,by unfold gap; omega⟩)
    · refine Or.inr ⟨by omega,ih _ ⟨by omega,by unfold gap; omega,?_⟩⟩
      rwa [show total n-(t-(2*n+3)) = total n+(2*n+3)-t by omega]

theorem eightHoles (m t : Nat) (h : 6 ≤ m) :
    Attain (m+2) t ↔ 2*m+3 ≤ t ∧ t ≤ total (m+1) ∧
    ¬gap (t-(2*m+3)) ∧ ¬gap (total (m+1)-t) := by
  rw [spectrum,gaps _ _ h,totStep]
  by_cases q : 2*m+3 ≤ t
  · rw [show total m-(t-(2*m+3)) = total m+(2*m+3)-t by omega]
    exact and_congr_right (fun _ => and_congr_left (fun _ => by omega))
  · simp [q]

end Wave

