import Std
namespace SepticPassport
set_option maxHeartbeats 6000000
abbrev Pairs := List (Nat × Nat)

def matchings : Nat → List Nat → List Pairs
  | _, [] => [[]]
  | 0, _ :: _ => []
  | k+1, x :: xs => xs.flatMap fun y =>
      (matchings k (xs.erase y)).map fun ps => (x,y) :: ps

def mate : Pairs → Nat → Nat
  | [], i => i
  | (x,y) :: ps, i => if i == x then y else if i == y then x else mate ps i

theorem exhaustive (t : Nat → Nat) (k : Nat) (v : List Nat)
    (len : v.length ≤ 2*k) (nd : v.Nodup)
    (ht : ∀ i ∈ v, t i ∈ v ∧ t i ≠ i ∧ t (t i) = i) :
    ∃ ps ∈ matchings k v, ∀ i ∈ v, mate ps i = t i := by
  induction k generalizing v with
  | zero =>
    have : v = [] := by simpa using len
    subst v
    exact ⟨[], by simp [matchings], by simp⟩
  | succ k ih =>
    cases v with
    | nil => exact ⟨[], by simp [matchings], by simp⟩
    | cons x xs =>
      obtain ⟨h, hx, hi⟩ := ht x (by simp)
      have hm : t x ∈ xs := (List.mem_cons.mp h).resolve_left hx
      have hlen : (xs.erase (t x)).length ≤ 2*k := by
        rw [List.length_erase_of_mem hm]
        simp only [List.length_cons] at len
        omega
      · have hx' := (List.nodup_cons.mp nd).1
        have hy' := (List.nodup_cons.mp nd).2.not_mem_erase (a := t x)
        have restricted : ∀ i ∈ xs.erase (t x), t i ∈ xs.erase (t x) ∧ t i ≠ i ∧ t (t i) = i := by
          intro i im
          have ix := List.mem_of_mem_erase im
          obtain ⟨h1,h2,h3⟩ := ht i (List.mem_cons_of_mem _ ix)
          have ne : t i ≠ x := by
            intro eq
            rw [eq] at h3
            exact hy' (h3.symm ▸ im)
          have ne' : t i ≠ t x := by
            intro eq
            rw [eq,hi] at h3
            exact hx' (h3.symm ▸ ix)
          exact ⟨(List.mem_erase_of_ne ne').mpr ((List.mem_cons.mp h1).resolve_left ne),h2,h3⟩
        obtain ⟨ps, pm, good⟩ := ih _ hlen ((List.nodup_cons.mp nd).2.erase _) restricted
        refine ⟨(x,t x)::ps, ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨t x, hm, List.mem_map.mpr ⟨ps, pm, rfl⟩⟩
        · intro i im
          by_cases i1 : i = x
          · simp [mate,i1]
          by_cases i2 : i = t x
          · simp [mate,i2,hx,hi]
          simp [mate,i1,i2,good i ((List.mem_erase_of_ne i2).mpr ((List.mem_cons.mp im).resolve_left i1))]


def sigma (a n i : Nat) : Nat :=
  if i = 0 then 0 else if i = a then 1 else if i+1 = n then a+1 else i+1

def acceptable (a n f : Nat) (ps : Pairs) : Bool :=
  let step := fun i => sigma a n (mate ps i)
  let v := List.range n
  v.countP (fun i => step i == i) == 1 &&
  v.countP (fun i => step (step i) == i) == 3 &&
  v.countP (fun i => step (step (step i)) == i) == f

def count (a n f y : Nat) : Nat :=
  (matchings (n/2-1) ((List.range' 1 (n-1)).erase y)).countP fun ps =>
    acceptable a n f ((0,y)::ps)

theorem eight : (count 3 8 1 1, count 3 8 1 4) = (4,0) := by decide +kernel
theorem tenA : count 2 10 4 1 = 0 := by decide +kernel
theorem tenB : count 2 10 4 3 = 10 := by decide +kernel
#print axioms exhaustive
#print axioms eight
#print axioms tenA
#print axioms tenB
end SepticPassport
