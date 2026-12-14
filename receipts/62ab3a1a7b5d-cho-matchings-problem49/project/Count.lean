import Sites
namespace Cho
variable {α : Type} {n k : Nat}
def unique [DecidableEq α] : List α → List α
 | [] => []
 | x::xs => let t := unique xs; if x ∈ t then t else x::t
theorem unique_ok [DecidableEq α] (l : List α) :
    (unique l).Nodup ∧ ∀ x, x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    rw [unique]; split
    · exact ⟨ih.1,by intro x; rw [ih.2,List.mem_cons]; grind⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption,ih.1⟩,by simp [ih.2]⟩
instance : DecidableEq (Match n k) := by unfold Match; infer_instance

def allM (n k : Nat) : List (Match n k) := unique ((pool n k).items.map decode)
theorem all_ok (n k : Nat) : (allM n k).Nodup ∧ ∀ x, x ∈ allM n k :=
  ⟨(unique_ok _).1,fun x => (unique_ok _).2 x |>.mpr
    (List.mem_map.mpr ⟨encode x,(pool n k).full _,decode_encode _⟩)⟩

def number (P : Match n k → Bool) := ((allM n k).filter P).length
theorem pair_count (f : Match n k → Match n k) (t : ∀ x, f (f x)=x)
    (P Q : Match n k → Bool) (u : ∀ x, P x=Q (f x)) : number P = number Q := by
  obtain ⟨a,b⟩ := all_ok n k
  have v : ((allM n k).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} ne e => ne (by rw [← t x,e,t])) a
  have s : ((allM n k).map f).Perm (allM n k) :=
    (List.perm_ext_iff_of_nodup v a).mpr (fun x =>
      ⟨fun _ => b x,fun _ => List.mem_map.mpr ⟨f x,b _,t x⟩⟩)
  have := (s.filter Q).length_eq
  rw [List.filter_map,List.length_map,show Q ∘ f=P from funext (fun x => (u x).symm)] at this
  exact this

def tau (n k : Nat) (x : W) := number (fun p : Match n k => decide (score p=x))
theorem tau_symmetry (n k : Nat) (x : W) : tau n k x=tau n k x.sw := by
  apply pair_count S S_twice
  intro p
  rw [symmetry]
  have e : (score p).sw=x.sw ↔ score p=x :=
    ⟨fun h => congrArg W.sw h,congrArg W.sw⟩
  simp [e]

def complement (k m : Nat) (x : W) : W := ⟨m-x.a,m-x.c,deg k m-x.w⟩
def inBox (k m : Nat) (x : W) := x.a≤m ∧ x.c≤m ∧ x.w≤deg k m
theorem complement_spec (p : Match n k) :
    score (R p) = complement k ((n-k)/2) (score p) := by
  have := reciprocal p
  rw [expandW (score (R p)),complement]; congr 1 <;> omega
theorem in_box (p : Match n k) : inBox k ((n-k)/2) (score p) := by
  have := reciprocal p; unfold inBox; omega
theorem c_eq {m : Nat} {x : W} (v : inBox k m x) :
    complement k m (complement k m x)=x := by
  rcases x with ⟨a,b,c⟩
  simp [inBox,complement] at v ⊢
  omega
theorem reciprocal_counts (n k : Nat) (x : W) (v : inBox k ((n-k)/2) x)
    (P : List Bool → Bool) :
    number (fun p : Match n k => P (shape p.val) && decide (score p=x)) =
    number (fun p : Match n k => P (shape p.val) &&
      decide (score p=complement k ((n-k)/2) x)) := by
  apply pair_count R R_twice
  intro p
  have e : score (R p) = complement k ((n-k)/2) x ↔ score p=x := by
    rw [complement_spec]
    exact ⟨fun h => by rw [← c_eq (in_box p),h,c_eq v],congrArg _⟩
  simp [(reciprocal p).2.2.2,e]
theorem problem49 (n k : Nat) (x : W) (v : inBox k ((n-k)/2) x) :
    tau n k x = tau n k x.sw ∧
    tau n k x = tau n k (complement k ((n-k)/2) x) :=
  ⟨tau_symmetry _ _ _,by simpa [tau] using reciprocal_counts n k x v (fun _ => true)⟩
end Cho
