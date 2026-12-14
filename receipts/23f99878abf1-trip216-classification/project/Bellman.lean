import Symmetry
set_option autoImplicit false
namespace Trip
def best (F : Rule) : Nat → V → Nat
 | 0,v => peak v
 | n+1,v => max (best F n (step F false v)) (best F n (step F true v))
theorem best_mono (F : Rule) (n : Nat) {v w : V} (h : below v w) :
    best F n v ≤ best F n w := by
  induction n generalizing v w with
  | zero => simp [best,peak]; unfold below at h; omega
  | succ n ih =>
    simp only [best]
    have l := ih (mono F false h)
    have r := ih (mono F true h)
    omega
theorem best_M (F : Rule) (n : Nat) : best F n root = M F n := by
  have aux (i k : Nat) : rowMax ((allRows F i).map (fun v => (best F k v,0,0))) ≤ M F (i+k) := by
    clear n
    induction k generalizing i with
    | zero =>
      apply (max_iff _ _).mpr
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      simpa [peak,best] using (max_iff _ _).mp (Nat.le_refl (M F i)) v hv
    | succ k ih =>
      rw [show i+(k+1)=i+1+k by omega]
      apply (max_iff _ _).mpr
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      have hh (b : Bool) : best F k (step F b v) ≤ M F (i+1+k) := by
        have h := (max_iff _ _).mp (ih (i+1)) _
          (List.mem_map.mpr ⟨_,allRows_spec.mpr (.next b (allRows_spec.mp hv)),rfl⟩)
        simpa [peak] using h
      simpa [peak,best] using Nat.max_le.mpr ⟨hh false,hh true⟩
  apply Nat.le_antisymm
  · simpa [allRows,root,rowMax,peak] using aux 0 n
  · have hh (i k : Nat) (v : V) (hv : Reach F i v) :
        best F k v ≤ best F (i+k) root := by
      induction hv generalizing k with
      | zero => simp
      | @next i x b h ih =>
        rw [show i+1+k=i+(k+1) by omega]
        apply Nat.le_trans _ (ih (k+1))
        cases b <;> simp [best] <;> omega
    exact (max_iff _ _).mpr fun x hx => hh n 0 x (allRows_spec.mp hx)

namespace A488
def f : Rule := (.p23,.e)
abbrev P := Nat × Nat
def diag (v : P) : V := (v.1,v.1,v.2)
def A (v : P) : P := (v.1+v.2,v.2)
def B (v : P) : P := (v.1,v.1+v.2)
def H (n : Nat) (v : P) := best f n (diag v)
theorem HM (n : Nat) : H n (1,1) = M f n := best_M _ _
theorem zero (v : P) : H 0 v = max v.1 v.2 := by simp [H,best,peak,diag]; omega
theorem one (v : P) : H 1 v = v.1+v.2 := by
  simp [H,best,peak,diag,step,go,f,perm]
theorem split (n : Nat) (v : P) :
    H (n+2) v = max (H (n+1) (B v)) (H n (A v)) := by
  have h := best_mono f n (v := step f true (step f false (diag v)))
    (w := step f false (step f true (diag v))) (by
      simp [below,step,go,f,perm,diag])
  let a := best f n (step f false (step f false (diag v)))
  let b := best f n (step f true (step f false (diag v)))
  let c := best f n (step f false (step f true (diag v)))
  let d := best f n (step f true (step f true (diag v)))
  change max (max a b) (max c d) = max (max c d) a
  change b ≤ c at h
  omega
theorem Hmono (n : Nat) {v w : P} (h : v.1 ≤ w.1 ∧ v.2 ≤ w.2) : H n v ≤ H n w :=
  best_mono f n ⟨h.1,h.1,h.2⟩
end A488
end Trip
