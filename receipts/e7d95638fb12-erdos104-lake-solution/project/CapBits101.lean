import CapSite101

/-!
# Relative finite queries for a raw board

The query alphabet includes every relative identity test. In particular
one need not follow pointers to decide that two ticks have the same owner.
A local index is never a global identifier.
-/
namespace CapBits101
open CapSite101 CapSquare101 CapPairs101 CapChart101 CapRoles101
variable {V I : Type}

abbrev Ref := Site × Nat
abbrev Query := Nat × List Ref
abbrev Code := Site → Query → Bool
abbrev Tests (I : Type) := Nat → List I → Prop

def plus (a b : Site) : Site := (a.1+b.1,a.2+b.2)
def zero : Site := (0,0)
def shift (a : Site) (ω : Code) : Code := fun z => ω (plus a z)

theorem shift_add (a b : Site) (ω : Code) : shift a (shift b ω)=shift (plus a b) ω := by
  funext z q
  have he : plus b (plus a z)=plus (plus a b) z := by
    unfold plus
    apply Prod.ext <;> dsimp only <;> omega
  unfold shift
  rw [he]

theorem shift_zero (ω : Code) : shift zero ω=ω := by
  funext z q
  have he : plus zero z=z := by simp [plus,zero]
  unfold shift
  rw [he]

noncomputable def tick (B : Board V I) (s : Site) (r : Ref) :=
  (B.ticksAt (plus s r.1))[r.2]?
noncomputable def mark (B : Board V I) (s : Site) (r : Ref) :=
  (B.marksAt (plus s r.1))[r.2]?
noncomputable def pair (B : Board V I) (s : Site) (r : Ref) :=
  (B.pairsAt (plus s r.1))[r.2]?

def roleID : Role → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3

noncomputable def read (B : Board V I) (h : Tests I) (s : Site) : Query → Prop
  | (0,[a]) => a.2 < (B.ticksAt (plus s a.1)).length
  | (1,[a]) => a.2 < (B.marksAt (plus s a.1)).length
  | (2,[a]) => a.2 < (B.pairsAt (plus s a.1)).length
  | (3,[a,b]) => ∃ v, tick B s a=some v ∧ tick B s b=some v
  | (4,[a,b]) => ∃ v e, tick B s a=some v ∧ mark B s b=some e ∧ (B.quad e).Uses v
  | (5,[a,b]) => ∃ v p, tick B s a=some v ∧ pair B s b=some p ∧ (p.1=v ∨ p.2=v)
  | (6,[a]) => ∃ v, tick B s a=some v ∧ B.role v=.A
  | (7,[a]) => ∃ v, tick B s a=some v ∧ B.role v=.B
  | (8,[a]) => ∃ v, tick B s a=some v ∧ B.role v=.C
  | (9,[a]) => ∃ v, tick B s a=some v ∧ B.role v=.D
  | (n+10,l) => ∃ es, l.mapM (mark B s)=some es ∧ h n es
  | _ => False

noncomputable def encode (B : Board V I) (h : Tests I) : Code := by
  classical
  exact fun s q => decide (read B h s q)

theorem encoded (B : Board V I) (h : Tests I) (s : Site) (q : Query) :
    encode B h s q=true ↔ read B h s q := by
  classical
  exact decide_eq_true_iff

def yes (ω : Code) (q : Query) := ω zero q=true

theorem at_shift (B : Board V I) (h : Tests I) (s : Site) (q : Query) :
    yes (shift s (encode B h)) q ↔ read B h s q := by
  have he : plus s zero=s := by simp [plus,zero]
  unfold yes shift
  rw [he,encoded]

def hasTick (ω : Code) (a : Ref) := yes ω (0,[a])
def hasMark (ω : Code) (a : Ref) := yes ω (1,[a])
def hasPair (ω : Code) (a : Ref) := yes ω (2,[a])
def same (ω : Code) (a b : Ref) := yes ω (3,[a,b])
def owns (ω : Code) (a b : Ref) := yes ω (4,[a,b])
def crosses (ω : Code) (a b : Ref) := yes ω (5,[a,b])
def role (ω : Code) (a : Ref) (i : Role) := yes ω (roleID i+6,[a])
def test (ω : Code) (n : Nat) (l : List Ref) := yes ω (n+10,l)

variable (B : Board V I) (h : Tests I) (s : Site) (a b : Ref)

theorem tick_eq : hasTick (shift s (encode B h)) a ↔ a.2 < (B.ticksAt (plus s a.1)).length :=
  at_shift B h s _
theorem mark_eq : hasMark (shift s (encode B h)) a ↔ a.2 < (B.marksAt (plus s a.1)).length :=
  at_shift B h s _
theorem pair_eq : hasPair (shift s (encode B h)) a ↔ a.2 < (B.pairsAt (plus s a.1)).length :=
  at_shift B h s _
theorem same_eq : same (shift s (encode B h)) a b ↔
    ∃ v, tick B s a=some v ∧ tick B s b=some v :=
  at_shift B h s _
theorem owns_eq : owns (shift s (encode B h)) a b ↔
    ∃ v e, tick B s a=some v ∧ mark B s b=some e ∧ (B.quad e).Uses v :=
  at_shift B h s _
theorem crosses_eq : crosses (shift s (encode B h)) a b ↔
    ∃ v p, tick B s a=some v ∧ pair B s b=some p ∧ (p.1=v ∨ p.2=v) :=
  at_shift B h s _
theorem role_eq (i : Role) : role (shift s (encode B h)) a i ↔
    ∃ v, tick B s a=some v ∧ B.role v=i := by
  cases i <;> exact at_shift B h s _
theorem test_eq (n : Nat) (l : List Ref) : test (shift s (encode B h)) n l ↔
    ∃ es, l.mapM (mark B s)=some es ∧ h n es := by
  unfold test
  rw [at_shift,read]

/-- The counts are evaluated at a translated site with the index preserved. -/
def indexed (k : Nat) (z : Site) (i : Nat) : Query := (k,[(z,i)])

noncomputable def localSize (B : Board V I) (k : Nat) (z : Site) : Nat :=
  match k with
  | 0 => (B.ticksAt z).length
  | 1 => (B.marksAt z).length
  | 2 => (B.pairsAt z).length
  | _ => 0

theorem count_eq {k : Nat} (hk : k<3) (z : Site) (i : Nat) :
    yes (shift s (encode B h)) (indexed k z i) ↔ i < localSize B k (plus s z) := by
  have he : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases he with rfl|rfl|rfl
  · exact tick_eq B h s (z,i)
  · exact mark_eq B h s (z,i)
  · exact pair_eq B h s (z,i)

def moveRef (t : Site) (a : Ref) : Ref := (plus t a.1,a.2)
def moveQuery (t : Site) (q : Query) : Query := (q.1,q.2.map (moveRef t))

theorem plus_assoc (a b c : Site) : plus a (plus b c)=plus (plus a b) c := by
  simp [plus,Int.add_assoc]

theorem tick_move (t : Site) : tick B s (moveRef t a) = tick B (plus s t) a := by
  simp [tick,moveRef,plus_assoc]
theorem mark_move (t : Site) : mark B s (moveRef t a) = mark B (plus s t) a := by
  simp [mark,moveRef,plus_assoc]
theorem pair_move (t : Site) : pair B s (moveRef t a) = pair B (plus s t) a := by
  simp [pair,moveRef,plus_assoc]

theorem map_move (t : Site) (l : List Ref) :
    (l.map (moveRef t)).mapM (mark B s) = l.mapM (mark B (plus s t)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.mapM_cons,mark_move,ih]

theorem read_move (t : Site) (q : Query) :
    read B h s (moveQuery t q) ↔ read B h (plus s t) q := by
  rcases q with ⟨n,l⟩
  by_cases hn : 10 ≤ n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    have he : n=k+10 := by omega
    clear hk
    subst n
    unfold moveQuery
    dsimp only
    rw [read,read,map_move]
  have he : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ <;>
    simp only [moveQuery,List.map_nil,List.map_cons,read,tick_move,mark_move,pair_move] <;>
    simp [moveRef,plus_assoc]

def Coherent (ω : Code) := ∀ t q, yes (shift t ω) q ↔ yes ω (moveQuery t q)

theorem coherent : Coherent (shift s (encode B h)) := by
  intro t q
  rw [shift_add,at_shift,at_shift,read_move]
  have he : plus t s=plus s t := by simp [plus,Int.add_comm]
  rw [he]

end CapBits101

#print axioms CapBits101.count_eq
#print axioms CapBits101.same_eq
#print axioms CapBits101.owns_eq
#print axioms CapBits101.crosses_eq
#print axioms CapBits101.test_eq
#print axioms CapBits101.read_move
#print axioms CapBits101.coherent
