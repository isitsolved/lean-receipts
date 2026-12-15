import Decode
namespace LF
def permutations (n : Nat) := perms (alphabet n)
def piScore (n : Nat) := P (alphabet n)
theorem alpha_hi (n : Nat) : hi (alphabet n) = n := by
  apply Nat.le_antisymm
  · rw [hi_le]; simp [alphabet,enc]; intros; omega
  · cases n with
    | zero => omega
    | succ n =>
      apply (hi_le _ _).mp (Nat.le_refl _) (n+1)
      simp [alphabet,enc]
theorem mex_spec (n c : Nat) (w : W) :
    c ≤ (S n w).u ↔ c ≤ n ∧ ∀ j < c, j ∈ w := by
  simp only [S,mex_iff (alpha_pos n),alpha_hi]
  simp [filled,alphabet,enc]
  grind
theorem perms_ok (n : Nat) :
    (permutations n).Nodup ∧ ∀ w, w ∈ permutations n ↔ w.Perm (List.range' 1 n) ∧ legal 0 w := by
  refine ⟨(gen_ok (alpha_good n) (Nat.le_refl _)).1.sublist List.filter_sublist,?_⟩
  intro w
  rw [permutations,perms,List.mem_filter,pool_mem (alpha_good n),avoid_iff,alpha_eq]
theorem distribution (n : Nat) : jointAt (permutations n) (inversions n) (piScore n) (S n) := by
  intro x z t nz c k f
  have eq : jointAt (perms (alphabet n)) (ipool (alphabet n)) (P (alphabet n)) (I (alphabet n)) := by
    have d := alpha_good n
    have p := alpha_pos n
    cases e : alphabet n with
    | nil =>
      intro x z t _ c k f
      rfl
    | cons m s =>
      rw [e] at d p
      exact concrete d (p _ List.mem_cons_self)
  rw [permutations,piScore,eq x z t nz c k f,inversions,total_map]
  apply total_congr
  intro w hw
  have h := enc_dec (encoded_pos hw)
  have a : inv (List.range n) (dec w) := ((inv_ok n).2 _).mp (List.mem_map.mpr ⟨w,hw,rfl⟩)
  rw [← score_eq a,h]

theorem conjecture42 (n : Nat) (a : Four) :
    (fiber4 (permutations n) (piScore n) a).length =
    (fiber4 (inversions n) (S n) a).length := four_eq (distribution n) a

theorem six_statistics (n : Nat) (a : Six) :
    (fiber (permutations n) (piScore n) a).length =
    (fiber (inversions n) (S n) a).length := six_eq (distribution n) a

def transfer (l r : List W) (p q : score) (w : W) :=
  (fiber r q (p w)).getD ((fiber l p (p w)).idxOf w) []
def forward (n : Nat) := transfer (permutations n) (inversions n) (piScore n) (S n)
def backward (n : Nat) := transfer (inversions n) (permutations n) (S n) (piScore n)

theorem transport {l r : List W} {p q : score} (hr : r.Nodup)
    (e : ∀ a, (fiber l p a).length = (fiber r q a).length) (w : W) (h : w ∈ l) :
    transfer l r p q w ∈ r ∧ q (transfer l r p q w) = p w ∧
    transfer r l q p (transfer l r p q w) = w := by
  have u := List.idxOf_lt_length_iff.mpr (show w ∈ fiber l p (p w) by simp [fiber,h])
  have v := Nat.lt_of_lt_of_eq u (e (p w))
  let i := (fiber l p (p w)).idxOf w
  have t : transfer l r p q w = (fiber r q (p w))[i] := by
    rw [transfer,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v]; rfl
  have m := List.mem_filter.mp (show transfer l r p q w ∈ fiber r q (p w)
      from t.symm ▸ List.getElem_mem v)
  have b : q (transfer l r p q w) = p w := (of_decide_eq_true m.2).symm
  have nd : (fiber r q (p w)).Nodup := hr.sublist List.filter_sublist
  refine ⟨m.1,b,?_⟩
  rw [transfer,b,t,nd.idxOf_getElem i v,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u]
  exact List.getElem_idxOf u

theorem forward_inverse (n : Nat) (w : W) (h : w ∈ permutations n) :
    forward n w ∈ inversions n ∧ S n (forward n w) = piScore n w ∧ backward n (forward n w) = w :=
  transport (inv_ok n).1 (six_statistics n) w h
theorem backward_inverse (n : Nat) (w : W) (h : w ∈ inversions n) :
    backward n w ∈ permutations n ∧ piScore n (backward n w) = S n w ∧ forward n (backward n w) = w :=
  transport (perms_ok n).1 (fun a => (six_statistics n a).symm) w h
end LF
