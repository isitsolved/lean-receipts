import Std

namespace Singer
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Field entries are binary coefficients of 1,u,u² with u³=u+1.
def shift (a : Nat) : Nat := (a*2)%8 ^^^ (if a < 4 then 0 else 3)
def mul (a b : Nat) : Nat :=
  (if b%2==1 then a else 0) ^^^ (if b/2%2==1 then shift a else 0) ^^^
  (if b/4%2==1 then shift (shift a) else 0)

abbrev M := List Nat
abbrev V := Nat × Nat × Nat × Nat
def e₁ : V := (1,0,0,0)
def idMat : M := [1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1]
def dot (a : M) (r : Nat) (v : V) :=
  mul a[r]! v.1 ^^^ mul a[r+1]! v.2.1 ^^^ mul a[r+2]! v.2.2.1 ^^^ mul a[r+3]! v.2.2.2
def mv (a : M) (v : V) : V := (dot a 0 v,dot a 4 v,dot a 8 v,dot a 12 v)
def mm (a b : M) : M :=
  (List.range 16).map fun i =>
    let j := i%4
    dot a (4*(i/4)) (b[j]!,b[j+4]!,b[j+8]!,b[j+12]!)

-- Zero-based indices in chronological order, acting on column vectors.
def word (G : List M) (W : List Nat) := W.foldl (fun p i => mm G[i]! p) idMat
def valid (a : M) := a.length == 16 && a.all (· < 8)
def input (G : List M) (W : List Nat) (a : M) :=
  G.length == 7 && G.all valid && W.all (· < 7) && valid a

def walk (a : M) : Nat → V → V
  | 0,v => v
  | k+1,v => walk a k (mv a v)

-- Exclude even the zero vector at every intermediate step.
def scan (a : M) (s : Nat) : Nat → V → Bool
  | 0,v => mv a v == (s,0,0,0)
  | k+1,v =>
    let w := mv a v
    w.2 != (0,0,0) && scan a s k w

def Exact (a : M) (s n : Nat) (v : V) : Prop :=
  walk a (n+1) v=(s,0,0,0) ∧
  ∀ k : Nat, 0 < k → k < n+1 → ∀ c : Nat, walk a k v ≠ (c,0,0,0)

theorem sound (a : M) (s n : Nat) (v : V) (h : scan a s n v=true) : Exact a s n v := by
  induction n generalizing v with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    exact ⟨h,by intro k hk hk'; omega⟩
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨fin,no⟩ := ih _ h.2
    refine ⟨fin,?_⟩
    intro k hk hk' c
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        intro e
        exact h.1 (congrArg Prod.snd e)
      | succ k => exact no (k+1) (by omega) (by omega) c

def G1 : List M := [[1,0,0,0,0,1,0,0,0,0,7,6,0,0,5,4],[1,0,0,0,0,1,0,0,5,4,3,7,3,5,7,5],[1,0,0,0,0,4,7,2,0,0,1,0,0,3,4,6],[2,2,0,4,3,3,5,4,0,0,1,0,2,5,7,0],[3,0,0,3,0,1,0,0,0,0,1,0,6,0,0,4],[1,3,4,0,0,0,5,0,0,3,5,0,0,2,1,1],[0,7,3,0,6,5,1,0,6,4,0,0,4,1,7,1]]
def W1 : List Nat := [2,1,5,2,5,6,0,1,4,1]
def A1 : M := [2,2,0,1,3,5,1,1,2,6,1,4,6,5,2,7]

def G2 : List M := [[1,0,0,0,0,1,0,0,0,0,3,2,0,0,6,7],[1,0,0,0,0,1,0,0,5,6,1,1,7,3,0,4],[1,0,0,0,0,4,3,6,0,0,1,0,0,3,1,3],[5,3,2,3,4,2,4,3,0,0,1,0,6,7,5,6],[5,2,1,4,0,1,0,0,0,0,1,0,6,3,4,7],[1,3,1,0,0,6,4,0,0,3,0,0,0,7,4,1],[4,1,5,0,2,5,2,0,2,4,3,0,3,6,3,1]]
def W2 : List Nat := [2,1,5,2,5,6,0,1,4,1]
def A2 : M := [4,1,3,6,3,0,5,7,1,6,5,7,3,1,3,4]

theorem products : input G1 W1 A1 ∧ input G2 W2 A2 ∧
    word G1 W1=A1 ∧ word G2 W2=A2 := by decide +kernel

theorem first : Exact A1 2 584 e₁ := sound _ _ _ _ (by decide +kernel)
theorem second : Exact A2 5 584 e₁ := sound _ _ _ _ (by decide +kernel)

def Orbit585 (a : M) (s : Nat) : Prop :=
  0 < s ∧ s < 8 ∧ walk a 585 e₁=(s,0,0,0) ∧
  ∀ k : Nat, 0 < k → k < 585 → ∀ c : Nat, walk a k e₁ ≠ (c,0,0,0)

theorem certificate : Orbit585 (word G1 W1) 2 ∧ Orbit585 (word G2 W2) 5 := by
  rw [products.2.2.1,products.2.2.2]
  exact ⟨⟨by decide,by decide,first⟩,⟨by decide,by decide,second⟩⟩

#print axioms certificate
#print axioms products
#print axioms first
#print axioms second
#print axioms sound
end Singer
