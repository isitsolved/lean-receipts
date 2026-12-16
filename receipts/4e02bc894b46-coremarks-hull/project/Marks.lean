import Std
set_option autoImplicit false
namespace Marks

/- Columns indexed by j describe the available right prefix.
   i is the length of the available left prefix in first occurrences. -/
abbrev Test := Nat → Nat → Prop
def MinPair (P : Test) (i j : Nat) : Prop :=
  P i j ∧ ∀ x y, x ≤ i → y ≤ j → P x y → x = i ∧ y = j
def demand (s t c d j : Nat) : Nat := if j < s then d else if j < t then c else 1
structure Table (P : Test) (s t c d : Nat) : Prop where
  times : s < t
  order : 1 < c ∧ c ≤ d
  mono : ∀ i j k, j ≤ k → P i j → P i k
  truncate : ∀ i j, P i j → demand s t c d j ≤ i ∧ P (demand s t c d j) j
  finish : P 1 t
  before : P c (t-1)

variable {P : Test} {s t c d : Nat}
theorem sharp (H : Table P s t c d) {i j : Nat} (h : MinPair P i j) :
    i = demand s t c d j := by
  obtain ⟨le,p⟩ := H.truncate i j h.1
  exact (h.2 _ _ le (Nat.le_refl j) p).1.symm

theorem distinct (P : Test) {x y i j : Nat} (a : MinPair P x i) (b : MinPair P y j)
    (lt : i < j) : y < x := by
  by_cases le : x ≤ y
  · have := (b.2 x i le (by omega) a.1).2
    omega
  omega

theorem levels (H : Table P s t c d) {i j : Nat} (h : MinPair P i j) :
    i = 1 ∨ i = c ∨ i = d := by
  rw [sharp H h]
  unfold demand
  split
  · omega
  split <;> omega

theorem noFour (H : Table P s t c d) {w x y z i j k l : Nat}
    (a : MinPair P w i) (b : MinPair P x j) (e : MinPair P y k) (f : MinPair P z l)
    (ij : i < j) (jk : j < k) (kl : k < l) : False := by
  have := H.order
  have h1 := distinct P a b ij
  have h2 := distinct P b e jk
  have h3 := distinct P e f kl
  have ha := levels H a
  have hb := levels H b
  have he := levels H e
  have hf := levels H f
  omega

theorem atEnd (H : Table P s t c d) : MinPair P 1 t := by
  refine ⟨H.finish,?_⟩
  intro i j hi hj p
  have h := (H.truncate i j p).1
  have := H.order
  unfold demand at h
  split at h
  · omega
  split at h <;> omega

theorem earliest (P : Test) {x j : Nat} (h : P x j) :
    ∃ k, k ≤ j ∧ P x k ∧ ∀ l, l < k → ¬P x l := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases q : ∃ l, l < j ∧ P x l
    · obtain ⟨l,hl,p⟩ := q
      obtain ⟨k,hk,hp,hmin⟩ := ih l hl p
      exact ⟨k,by omega,hp,hmin⟩
    exact ⟨j,by omega,h,fun l hl p => q ⟨l,hl,p⟩⟩

theorem second (H : Table P s t c d) : ∃ j, j < t ∧ MinPair P c j := by
  obtain ⟨j,hj,hp,hmin⟩ := earliest P H.before
  have := H.times
  refine ⟨j,by omega,hp,?_⟩
  intro x y hx hy p
  have lo := (H.truncate x y p).1
  have ord := H.order
  have xc : x = c := by
    unfold demand at lo
    split at lo
    · omega
    split at lo <;> omega
  subst x
  by_cases yl : y < j
  · exact False.elim (hmin y yl p)
  omega

def Three (P : Test) : Prop :=
  ∃ x y z i j k, i < j ∧ j < k ∧ MinPair P x i ∧ MinPair P y j ∧ MinPair P z k

theorem thirdIff (H : Table P s t c d) :
    Three P ↔ c < d ∧ 0 < s ∧ P d (s-1) := by
  constructor
  · rintro ⟨x,y,z,i,j,k,ij,jk,a,b,e⟩
    have h1 := distinct P a b ij
    have h2 := distinct P b e jk
    have ha := levels H a
    have hb := levels H b
    have he := levels H e
    have := H.order
    have xd : x = d := by omega
    have li : i < s := by
      have m := sharp H a
      unfold demand at m
      split at m
      · omega
      split at m <;> omega
    subst x
    exact ⟨by omega,by omega,H.mono d i (s-1) (by omega) a.1⟩
  · rintro ⟨cd,hs,h⟩
    obtain ⟨i,hi,hp,hmin⟩ := earliest P h
    obtain ⟨j,hj,b⟩ := second H
    have sj : s ≤ j := by
      have q := sharp H b
      unfold demand at q
      split at q <;> omega
    refine ⟨d,c,1,i,j,t,by omega,hj,?_,b,atEnd H⟩
    refine ⟨hp,?_⟩
    intro x y hx hy p
    have lo := (H.truncate x y p).1
    have yd : y < s := by omega
    simp [demand,yd] at lo
    have : x = d := by omega
    subst x
    by_cases yl : y < i
    · exact False.elim (hmin y yl p)
    omega

-- The four indicators are evaluated on a protected base. The last
-- corresponds to a protected joint successor when both moves are legal.
def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0
theorem maximal (l r a b : Prop) [Decidable l] [Decidable r] [Decidable a] [Decidable b] :
    1 - bit (l ∧ ¬a) - bit (r ∧ ¬b) + bit (l ∧ r ∧ ¬a ∧ ¬b) =
    bit ((l → a) ∧ (r → b)) := by
  unfold bit
  by_cases L : l <;> by_cases R : r <;> by_cases A : a <;> by_cases B : b <;> simp [L,R,A,B]

-- Two overlapping filled subintervals strictly inside the common
-- intersection stay strictly inside after taking their hull.
theorem hull {a b i j k l : Nat} (ai : a < i) (jb : j < b)
    (ak : a < k) (lb : l < b) :
    a < min i k ∧ max j l < b := by omega

-- Initial deficit r. x,y,z,w are values of u at r through r-3.
-- A through D are values of the dual sequence at r+1 through r+4.
def flux (r x y z w A B C D : Rat) : Rat :=
  x*((4*r+2)*A+4*r*B-4*C-2*D)+y*((4*r-4)*A-4*B-2*C)+z*(-4*A-2*B)-2*w*A

theorem balance (r x y z w v p A B C D : Rat)
    (dual : r*r*p=(4*r+2)*A+4*r*B-4*C-2*D) :
    flux (r-1) y z w v p A B C - flux r x y z w A B C D =
    p*((4*r-2)*y+(4*r-8)*z-4*w-2*v-r*r*x) := by
  unfold flux
  have hh := congrArg (fun q : Rat => x*q) dual
  grind

theorem boundary (A B C D : Rat) :
    flux 0 1 0 0 0 A B C D = 2*(A-2*C-D) := by
  unfold flux
  grind

theorem conserve (F p : Nat → Rat) (h : ∀ i, F i - F (i+1) = p (i+1)) (n : Nat) :
    ((List.range n).map (fun i => p (i+1))).sum = F 0 - F n := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := h n
    grind

theorem forward (r x y z w : Rat) :
    4*r*(x+y)-(2*x+2*y+4*y+2*y+4*z+2*w) =
    (4*r-2)*x+(4*r-8)*y-4*z-2*w := by grind

-- Lifting a lower bound from the generating rays of a positive cone.
theorem rayBound (v : List (Rat × Rat)) (lo : Rat)
    (h : ∀ x ∈ v, lo*x.2 ≤ x.1) :
    lo*(v.map Prod.snd).sum ≤ (v.map Prod.fst).sum := by
  induction v with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    grind

end Marks
#print axioms Marks.sharp
#print axioms Marks.distinct
#print axioms Marks.levels
#print axioms Marks.noFour
#print axioms Marks.atEnd
#print axioms Marks.earliest
#print axioms Marks.second
#print axioms Marks.thirdIff
#print axioms Marks.maximal
#print axioms Marks.hull
#print axioms Marks.balance
#print axioms Marks.boundary
#print axioms Marks.conserve
#print axioms Marks.forward
#print axioms Marks.rayBound
