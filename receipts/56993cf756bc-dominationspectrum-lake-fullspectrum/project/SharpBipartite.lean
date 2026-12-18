import SharpGraph

/-! The integer target and the bipartite witnesses, valid at every deficiency. -/
namespace DMatch.Sharp
open Classical Graph
noncomputable section
set_option autoImplicit false

def H (d p : Nat) := max (d + (d+p-1)/p) (2 + 2*((d+1)/2))

def gap (d p q : Nat) :=
  if q = 0 then (H d p + 1)/2 - 2 else if q = 1 then H d p / 2 - 2 else d - 2

def Attained (d p q : Nat) : Prop :=
  ∃ (n m r : Nat) (G : Graph (Fin n)), Certificate G d p q m r ∧ m = r + gap d p q

/-- K_{d,d+q}. The labels 0 and 1 distinguish its two parts. -/
theorem bipartite {d p : Nat} (hd : 1 ≤ d) (hp : 1 ≤ p) (q : Nat) :
    Certificate (multi (2*d+q) (color d 1 (fun _ => 0))) d p q d (if d = 1 then 1 else 2) := by
  have s : Pieces d 1 (d+q) (fun _ => 0) := by
    refine ⟨fun _ _ => Nat.zero_lt_one,?_,?_⟩
    · intro i j _ hj _; omega
    · intro h i hi; obtain ⟨j,hj,ne⟩ := partner hi h; exact ⟨j,hj,ne,rfl⟩
  exact build s hd (by omega) (by omega) hp (by omega) rfl (by omega) (Or.inl rfl)

theorem H_one {p : Nat} (hp : 1 ≤ p) : H 1 p = 4 := by
  have a : 1+p-1 = p := by omega
  unfold H; rw [a,Nat.div_self hp]; rfl

/-- This includes K_{1,1}, with one edge and domination number one. -/
theorem stars {p : Nat} (hp : 1 ≤ p) (q : Nat) : Attained 1 p q := by
  refine ⟨_,_,_,_,bipartite (d:=1) (by decide) hp q,?_⟩
  simp [gap,H_one hp]

theorem exposed {d p q : Nat} (hd : 1 ≤ d) (hp : 1 ≤ p) (hq : 2 ≤ q) : Attained d p q := by
  refine ⟨_,_,_,_,bipartite hd hp q,?_⟩
  unfold gap; rw [if_neg (show q ≠ 0 by omega),if_neg (show q ≠ 1 by omega)]
  split <;> omega

end
end DMatch.Sharp
