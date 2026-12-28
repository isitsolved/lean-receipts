import Std

/-! Convex paths in the alternating-sign-matrix threshold poset.
    An orientation has N edges. The order of the ambient ASM is m+2.
    Words, colours and positions are indexed from 0, with arbitrary padding
    outside their active intervals.  Layout of coordinates: a,b,c,d. -/

namespace ASMPath
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

theorem ext {x y : V} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

def mass (x : V) := x.a + x.b + x.c + x.d
def Valid (m : Int) (x : V) :=
  mass x = m ∧ 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d

def LEp (x y : V) := y.a ≤ x.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ y.d ≤ x.d
def Goes (s : Bool) (x y : V) := if s then LEp x y else LEp y x
def Between (s : Bool) (x y z : V) := Goes s x z ∧ Goes s z y

inductive Color where
  | ab | ac | db | dc
  deriving DecidableEq, Repr

def add (x y : V) : V := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def offset (s : Bool) (t : Int) : Int := if s then t else -t
def move (s : Bool) (C : Color) (t : Int) (x : V) : V :=
  let e := offset s t
  match C with
  | .ab => ⟨x.a-e, x.b+e, x.c, x.d⟩
  | .ac => ⟨x.a-e, x.b, x.c+e, x.d⟩
  | .db => ⟨x.a, x.b+e, x.c, x.d-e⟩
  | .dc => ⟨x.a, x.b, x.c+e, x.d-e⟩

def Flat (w : Nat → Bool) (i j : Nat) (s : Bool) :=
  ∀ k, i ≤ k → k < j → w k = s

structure Embedded (N : Nat) (m : Int) (w : Nat → Bool) (p : Nat → V) : Prop where
  valid : ∀ i, i ≤ N → Valid m (p i)
  induced : ∀ i j, i < j → j ≤ N → ∀ s, Goes s (p i) (p j) ↔ Flat w i j s
  convex : ∀ i j, i < j → j ≤ N → ∀ s z, Valid m z →
    Between s (p i) (p j) z → ∃ l, i ≤ l ∧ l ≤ j ∧ p l = z

variable {N : Nat} {m : Int} {w : Nat → Bool} {p : Nat → V}
variable {col : Nat → Color} {x y z : V} {s : Bool}

theorem goes_refl (s) (x) : Goes s x x := by
  cases s <;> simp [Goes, LEp]

theorem goes_trans (h : Goes s x y) (k : Goes s y z) : Goes s x z := by
  cases s <;> simp [Goes, LEp] at * <;> omega

theorem embedded_inj (h : Embedded N m w p) {i j : Nat}
    (hij : i < j) (hj : j ≤ N) : p i ≠ p j := by
  intro he
  have hh (d : Bool) := ((h.induced i j hij hj d).mp
    (by rw [he]; exact goes_refl d _)) i (Nat.le_refl i) hij
  have eq := (hh true).symm.trans (hh false)
  contradiction

theorem move_valid_between (hx : Valid m x) (hy : Valid m y) (h : Between s x y z)
    (hm : mass z = m) : Valid m z := by
  cases s <;> simp [Valid, Between, Goes, LEp] at * <;> omega

theorem up_first (hx : Valid m x) (hy : Valid m y) (h : LEp x y) (hne : x ≠ y) :
    ∃ C, Between true x y (move true C 1 x) := by
  have ne : ¬(x.a=y.a ∧ x.b=y.b ∧ x.c=y.c ∧ x.d=y.d) :=
    fun he => hne (ext he.1 he.2.1 he.2.2.1 he.2.2.2)
  simp only [Valid, mass, LEp] at hx hy h
  by_cases ha : y.a < x.a
  · by_cases hb : x.b < y.b
    · exact ⟨.ab, by simp [Between, Goes, LEp, move, offset]; omega⟩
    · exact ⟨.ac, by simp [Between, Goes, LEp, move, offset]; omega⟩
  · by_cases hb : x.b < y.b
    · exact ⟨.db, by simp [Between, Goes, LEp, move, offset]; omega⟩
    · exact ⟨.dc, by simp [Between, Goes, LEp, move, offset]; omega⟩

theorem down_first (hx : Valid m x) (hy : Valid m y) (h : LEp y x) (hne : x ≠ y) :
    ∃ C, Between false x y (move false C 1 x) := by
  have ne : ¬(x.a=y.a ∧ x.b=y.b ∧ x.c=y.c ∧ x.d=y.d) :=
    fun he => hne (ext he.1 he.2.1 he.2.2.1 he.2.2.2)
  simp only [Valid, mass, LEp] at hx hy h
  by_cases ha : x.a < y.a
  · by_cases hb : y.b < x.b
    · exact ⟨.ab, by simp [Between, Goes, LEp, move, offset]; omega⟩
    · exact ⟨.ac, by simp [Between, Goes, LEp, move, offset]; omega⟩
  · by_cases hb : y.b < x.b
    · exact ⟨.db, by simp [Between, Goes, LEp, move, offset]; omega⟩
    · exact ⟨.dc, by simp [Between, Goes, LEp, move, offset]; omega⟩

theorem mass_move (s C t x) : mass (move s C t x) = mass x := by
  cases C <;> simp [mass, move] <;> omega

theorem move_ne (s C x) : move s C 1 x ≠ x := by
  intro e
  have ha := congrArg V.a e
  have hd := congrArg V.d e
  cases s <;> cases C <;> simp [move, offset] at ha hd <;> omega

theorem cover (h : Embedded N m w p) (i : Nat) (hi : i < N) :
    ∃ C, p (i+1) = move (w i) C 1 (p i) := by
  have hx := h.valid i (by omega)
  have hy := h.valid (i+1) hi
  have hn := embedded_inj h (Nat.lt_succ_self i) hi
  have le := (h.induced i (i+1) (Nat.lt_succ_self i) hi (w i)).mpr
    (by
        intro k hk hk'
        have : k=i := by omega
        rw [this])
  have aux : ∃ C, Between (w i) (p i) (p (i+1)) (move (w i) C 1 (p i)) := by
    cases eq : w i
    · rw [eq] at le; exact down_first hx hy le hn
    · rw [eq] at le; exact up_first hx hy le hn
  obtain ⟨C,hC⟩ := aux
  obtain ⟨l,hl,hl',he⟩ := h.convex i (i+1) (by omega) hi (w i) _
    (move_valid_between hx hy hC ((mass_move _ _ _ _).trans hx.1)) hC
  have : l ≠ i := by intro el; rw [el] at he; exact move_ne _ _ _ he.symm
  have : l=i+1 := by omega
  exact ⟨C, this ▸ he⟩

def Steps (N : Nat) (w : Nat → Bool) (col : Nat → Color) (p : Nat → V) :=
  ∀ i, i < N → p (i+1) = move (w i) (col i) 1 (p i)

theorem reverse_two (s A B x) :
    Between s x (move s B 1 (move s A 1 x)) (move s B 1 x) := by
  cases s <;> cases A <;> cases B <;> simp [Between, Goes, LEp, move, offset] <;> omega

theorem same_move (s A B x) (h : move s A 1 x = move s B 1 x) : A = B := by
  have ha := congrArg V.a h
  have hb := congrArg V.b h
  cases s <;> cases A <;> cases B <;> simp [move, offset] at * <;> omega

theorem two_ne (s A B x) : move s B 1 (move s A 1 x) ≠ move s B 1 x := by
  intro h
  have ha := congrArg V.a h
  have hd := congrArg V.d h
  cases A <;> cases B <;> cases s <;> simp [move, offset] at ha hd <;> omega

def Rigid (N : Nat) (w : Nat → Bool) (col : Nat → Color) :=
  ∀ i, i+1 < N → w i = w (i+1) → col i = col (i+1)

theorem rigidity (h : Embedded N m w p) (st : Steps N w col p) : Rigid N w col := by
  intro i hi hs
  have he := st (i+1) hi
  rw [←hs, st i (by omega)] at he
  have hb : Between (w i) (p i) (p (i+2)) (move (w i) (col (i+1)) 1 (p i)) := by
    rw [he]; exact reverse_two _ _ _ _
  have hx := h.valid i (by omega)
  obtain ⟨l,hl,hl',he'⟩ := h.convex i (i+2) (by omega) hi (w i) _
    (move_valid_between hx (h.valid _ hi) hb ((mass_move _ _ _ _).trans hx.1)) hb
  have h1 : l ≠ i := by intro el; rw [el] at he'; exact move_ne _ _ _ he'.symm
  have h2 : l ≠ i+2 := by intro el; rw [el,he] at he'; exact two_ne _ _ _ _ he'
  have el : l=i+1 := by omega
  rw [el,st i (by omega)] at he'
  exact same_move _ _ _ _ he'

end ASMPath

namespace ASMPath
set_option maxHeartbeats 4000000

variable {N : Nat} {m : Int} {w : Nat → Bool} {p : Nat → V}
variable {col : Nat → Color} {x y z : V} {s : Bool}

theorem move_zero (s C x) : move s C 0 x = x := by
  cases s <;> cases C <;> cases x <;> simp [move,offset]

theorem move_succ (s C x t) : move s C 1 (move s C t x) = move s C (t+1) x := by
  cases s <;> cases C <;> apply ext <;> simp [move, offset] <;> omega

theorem one_run {i j : Nat} (st : Steps N w col p) (rg : Rigid N w col)
    (le : i ≤ j) (hj : j ≤ N) (hw : Flat w i j s) :
    p j = move s (col i) ((j:Int)-i) (p i) ∧ (i < j → col (j-1) = col i) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [move_zero]
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; simp [move_zero]
    have hij : i ≤ j := by omega
    obtain ⟨prev,eq⟩ := ih hij (by omega) (by
      intro k hk hkj; exact hw k hk (by omega))
    have cj : col j = col i := by
      by_cases heq : i=j
      · rw [heq]
      have step : j-1+1=j := by omega
      have e := rg (j-1) (by omega)
        ((hw (j-1) (by omega) (by omega)).trans (hw (j-1+1) (by omega) (by omega)).symm)
      rw [step] at e
      exact e.symm.trans (eq (by omega))
    constructor
    · rw [st j hj, hw j hij (by omega), cj, prev, move_succ]
      have hcast : ((j:Int)-i)+1 = ((j+1:Nat):Int)-i := by omega
      rw [hcast]
    · simp [cj]

theorem move_goes (s C x t) (h : 0 ≤ t) : Goes s x (move s C t x) := by
  cases s <;> cases C <;> simp [Goes, LEp, move, offset] <;> omega

theorem move_interval (s C x y t) (hm : mass y = mass x)
    (h : Between s x (move s C t x) y) :
    ∃ u : Int, 0 ≤ u ∧ u ≤ t ∧ y = move s C u x := by
  let u := offset s t
  cases s
  · refine ⟨x.b+x.c-y.b-y.c, ?_, ?_, ?_⟩
    all_goals cases C <;> simp [mass, Between, Goes, LEp, move, offset] at hm h ⊢
    all_goals first | omega | (apply ext <;> simp <;> omega)
  · refine ⟨y.b+y.c-x.b-x.c, ?_, ?_, ?_⟩
    all_goals cases C <;> simp [mass, Between, Goes, LEp, move, offset] at hm h ⊢
    all_goals first | omega | (apply ext <;> simp <;> omega)

def Admissible (N : Nat) (w : Nat → Bool) (col : Nat → Color) (p : Nat → V) :=
  Rigid N w col ∧
  ∀ i j, i < j → j ≤ N → ∀ s, Goes s (p i) (p j) → Flat w i j s

theorem embedded_iff (st : Steps N w col p) :
    Embedded N m w p ↔ (∀ i, i ≤ N → Valid m (p i)) ∧ Admissible N w col p := by
  constructor
  · intro h
    exact ⟨h.valid, rigidity h st, fun i j hi hj s => (h.induced i j hi hj s).mp⟩
  rintro ⟨hv,rg,ho⟩
  constructor
  · exact hv
  · intro i j hi hj s
    refine ⟨ho i j hi hj s, ?_⟩
    intro hw
    rw [(one_run st rg (by omega) hj hw).1]
    exact move_goes _ _ _ _ (by omega)
  · intro i j hi hj s z hz hb
    have hw := ho i j hi hj s (goes_trans hb.1 hb.2)
    rw [(one_run st rg (by omega) hj hw).1] at hb
    have hm := hz.1.trans (hv i (by omega)).1.symm
    obtain ⟨u,hu,hu',he⟩ := move_interval _ _ _ _ _ hm hb
    refine ⟨i+u.toNat, by omega, by omega, ?_⟩
    have hw' : Flat w i (i+u.toNat) s := by
      intro k hki hkj; exact hw k hki (by omega)
    rw [(one_run st rg (by omega) (by omega) hw').1, he]
    have hcast : ((i+u.toNat:Nat):Int)-i = u := by omega
    rw [hcast]

def track (w : Nat → Bool) (col : Nat → Color) : Nat → V
  | 0 => ⟨0,0,0,0⟩
  | i+1 => move (w i) (col i) 1 (track w col i)

def walk (w : Nat → Bool) (col : Nat → Color) (x : V) (i : Nat) :=
  add x (track w col i)

theorem walk_start (w col x) : walk w col x 0 = x := by
  cases x; simp [walk, track, add]

theorem walk_steps (N w col x) : Steps N w col (walk w col x) := by
  intro i _
  simp only [walk,track]
  cases col i <;> apply ext <;> simp [move,add] <;> omega

theorem walk_mass (w col x i) : mass (walk w col x i) = mass x := by
  induction i with
  | zero => rw [walk_start]
  | succ i ih =>
    rw [walk_steps (i+1) w col x i (by omega), mass_move, ih]

theorem realize (st : Steps N w col p) (i) (h : i ≤ N) : p i = walk w col (p 0) i := by
  induction i with
  | zero => rw [walk_start]
  | succ i ih =>
    rw [st i h, walk_steps N w col (p 0) i h, ih (by omega)]

theorem translate (s x y z) : Goes s (add x y) (add x z) ↔ Goes s y z := by
  cases s <;> simp [Goes,LEp,add] <;> omega

theorem walk_criterion (N m w col x) :
    Embedded N m w (walk w col x) ↔
    (∀ i, i ≤ N → Valid m (walk w col x i)) ∧ Admissible N w col (track w col) := by
  rw [embedded_iff (walk_steps N w col x)]
  simp only [Admissible,walk,translate]

def demand (f : Nat → Int) : Nat → Int
  | 0 => -f 0
  | n+1 => max (demand f n) (-f (n+1))

theorem demand_le (f : Nat → Int) (x : Int) (N : Nat) :
    demand f N ≤ x ↔ ∀ i, i ≤ N → 0 ≤ x + f i := by
  induction N with
  | zero => simp [demand]; omega
  | succ N ih =>
    have eq : demand f (N+1) ≤ x ↔ demand f N ≤ x ∧ -f (N+1) ≤ x := by
      rw [demand]; omega
    rw [eq, ih]
    constructor
    · rintro ⟨hh,hx⟩ i hi
      by_cases h : i ≤ N
      · exact hh i h
      have e : i=N+1 := by omega
      rw [e]; omega
    · intro hh
      have hx := hh (N+1) (by omega)
      exact ⟨fun i hi => hh i (by omega), by omega⟩

def base (N : Nat) (w : Nat → Bool) (col : Nat → Color) : V :=
  ⟨demand (fun i => (track w col i).a) N, demand (fun i => (track w col i).b) N,
   demand (fun i => (track w col i).c) N, demand (fun i => (track w col i).d) N⟩

def Dom (x y : V) := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d

theorem valid_iff (N m w col x) :
    (∀ i, i ≤ N → Valid m (walk w col x i)) ↔ mass x = m ∧ Dom (base N w col) x := by
  simp only [Dom,base,demand_le,Valid,walk_mass]
  constructor
  · intro h
    exact ⟨(h 0 (by omega)).1, fun i hi => (h i hi).2.1,
      fun i hi => (h i hi).2.2.1, fun i hi => (h i hi).2.2.2.1,
      fun i hi => (h i hi).2.2.2.2⟩
  · rintro ⟨hm,ha,hb,hc,hd⟩ i hi
    exact ⟨hm,ha i hi,hb i hi,hc i hi,hd i hi⟩

theorem classification (N m w col x) :
    Embedded N m w (walk w col x) ↔
    (mass x = m ∧ Dom (base N w col) x) ∧ Admissible N w col (track w col) := by
  rw [walk_criterion, valid_iff]

theorem every_embedding (h : Embedded N m w p) :
    ∃ col, Steps N w col p ∧ (∀ i, i ≤ N → p i = walk w col (p 0) i) ∧
      Embedded N m w (walk w col (p 0)) := by
  classical
  have e : ∀ i, ∃ C, i < N → p (i+1) = move (w i) C 1 (p i) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨C,hC⟩ := cover h i hi; exact ⟨C,fun _ => hC⟩
    · exact ⟨.ab,fun h' => False.elim (hi h')⟩
  let col := fun i => Classical.choose (e i)
  have st : Steps N w col p := fun i => Classical.choose_spec (e i)
  refine ⟨col, st, realize st, ?_⟩
  constructor
  · intro i hi; rw [← realize st i hi]; exact h.valid i hi
  · intro i j hij hj d
    rw [← realize st i (by omega),← realize st j hj]
    exact h.induced i j hij hj d
  · intro i j hij hj d z hz hb
    rw [← realize st i (by omega),← realize st j hj] at hb
    obtain ⟨l,hl,hl',he⟩ := h.convex i j hij hj d z hz hb
    exact ⟨l,hl,hl',(realize st l (by omega)).symm.trans he⟩

theorem minimum_order (N m w) :
    (∃ p, Embedded N m w p) ↔
    ∃ col, Admissible N w col (track w col) ∧ mass (base N w col) ≤ m := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨col,_,_,hp⟩ := every_embedding h
    obtain ⟨⟨hm,hd⟩,ha⟩ := (classification _ _ _ _ _).mp hp
    refine ⟨col,ha,?_⟩
    simp only [Dom,mass] at hd hm ⊢
    omega
  · rintro ⟨col,ha,hle⟩
    let b := base N w col
    let x := { b with a := b.a + (m - mass b) }
    refine ⟨walk w col x,(classification _ _ _ _ _).mpr ⟨⟨?_,?_⟩,ha⟩⟩
    · simp only [x,mass]; omega
    · change Dom b x
      change mass b ≤ m at hle
      simp only [Dom,x]; omega

#print axioms classification
#print axioms every_embedding
#print axioms minimum_order
end ASMPath

namespace ASMPath
set_option maxHeartbeats 4000000
variable {N : Nat} {m : Int} {w : Nat → Bool} {p : Nat → V}
variable {col : Nat → Color} {x y z : V} {s : Bool}

def Turns (N : Nat) (w : Nat → Bool) (col : Nat → Color) :=
  ∀ i, i+1 < N → w i ≠ w (i+1) → col i ≠ col (i+1)

/-- The displacement test on pairs of whole constant runs, including the
    harmless case of a single run, when the conclusion is automatic. -/
def WholeRuns (N : Nat) (w : Nat → Bool) (col : Nat → Color) :=
  Rigid N w col ∧ Turns N w col ∧
  ∀ i j, i < j → j ≤ N → ∀ s, w i = s → w (j-1) = s →
    (i=0 ∨ w (i-1) ≠ s) → (j=N ∨ w j ≠ s) →
    Goes s (track w col i) (track w col j) → Flat w i j s

theorem track_steps (N w col) : Steps N w col (track w col) := by
  intro i _; rw [track]

theorem backward (s t C x) (hne : t ≠ s) : Goes s (move t C 1 x) x := by
  cases s <;> cases t <;> cases C <;> simp [Goes,LEp,move,offset] at * <;> omega

theorem mixed_left (s t A B x u) (hne : t ≠ s) (hc : A ≠ B)
    (h : Goes s x (move s B u (move t A 1 x))) : False := by
  cases s <;> cases t <;> cases A <;> cases B <;> simp [Goes,LEp,move,offset] at * <;> omega

theorem mixed_right (s t A B x u) (hne : t ≠ s) (hc : A ≠ B)
    (h : Goes s x (move t B 1 (move s A u x))) : False := by
  cases s <;> cases t <;> cases A <;> cases B <;> simp [Goes,LEp,move,offset] at * <;> omega

theorem wrong (s t A x) (hne : t ≠ s) (h : Goes s x (move t A 1 x)) : False := by
  cases s <;> cases t <;> cases A <;> simp [Goes,LEp,move,offset] at * <;> omega

theorem to_turns (ha : Admissible N w col (track w col)) : Turns N w col := by
  intro i hi hw he
  have back : track w col (i+2) = track w col i := by
    rw [track,track,he]
    generalize track w col i = x
    generalize h1 : w i = u at *
    generalize h2 : w (i+1) = v at *
    cases u <;> cases v <;> simp at hw
    all_goals cases col (i+1) <;> apply ext <;> simp [move,offset] <;> omega
  have flat := ha.2 i (i+2) (by omega) hi (w i) (by rw [back]; exact goes_refl _ _)
  exact hw (flat (i+1) (by omega) (by omega)).symm

theorem left_extension (w : Nat → Bool) (i : Nat) (s : Bool) (h : w i = s) :
    ∃ k, k ≤ i ∧ (k=0 ∨ w (k-1) ≠ s) ∧ w k = s ∧ Flat w k i s := by
  induction i with
  | zero => exact ⟨0, by omega, Or.inl rfl,h, by intro j hj hj'; omega⟩
  | succ i ih =>
    by_cases h' : w i = s
    · obtain ⟨k,hk,hb,hw,hf⟩ := ih h'
      refine ⟨k,by omega,hb,hw,?_⟩
      intro l hl hl'
      by_cases he : l=i
      · rw [he,h']
      · exact hf l hl (by omega)
    · exact ⟨i+1,by omega, Or.inr h',h, by intro j hj hj'; omega⟩

theorem right_extension (w : Nat → Bool) (j N : Nat) (s : Bool) (hj : j ≤ N) (h : w (j-1) = s) :
    ∃ k, j ≤ k ∧ k ≤ N ∧ (k=N ∨ w k ≠ s) ∧ w (k-1) = s ∧ Flat w j k s := by
  by_cases last : j=N ∨ w j ≠ s
  · exact ⟨j,by omega,hj,last,h,by intro l hl hl'; omega⟩
  have lt : j<N := by
    have : j ≠ N := fun e => last (Or.inl e)
    omega
  have he : w j = s := by
    by_cases e : w j = s
    · exact e
    · exact False.elim (last (Or.inr e))
  obtain ⟨k,hk,hk',hb,hw,hf⟩ := right_extension w (j+1) N s lt he
  refine ⟨k,by omega,hk',hb,hw,?_⟩
  intro l hl hl'
  by_cases eq : l=j
  · rw [eq,he]
  · exact hf l (by omega) hl'
termination_by N-j

theorem complete_test (H : WholeRuns N w col) (i j : Nat) (hi : i < j) (hj : j ≤ N)
    (s : Bool) (h : Goes s (track w col i) (track w col j)) : Flat w i j s := by
  have st := track_steps N w col
  by_cases hs : w i = s
  · by_cases ht : w (j-1) = s
    · obtain ⟨a,ha,hba,hwa,hfa⟩ := left_extension w i s hs
      obtain ⟨b,hb,hb',hbb,hwb,hfb⟩ := right_extension w j N s hj ht
      have step1 := (one_run st H.1 ha (by omega) hfa).1
      have step2 := (one_run st H.1 hb hb' hfb).1
      have g1 : Goes s (track w col a) (track w col i) := by
        rw [step1]; exact move_goes _ _ _ _ (by omega)
      have g2 : Goes s (track w col j) (track w col b) := by
        rw [step2]; exact move_goes _ _ _ _ (by omega)
      have hf := H.2.2 a b (by omega) hb' s hwa hwb hba hbb
        (goes_trans (goes_trans g1 h) g2)
      exact fun k hk hk' => hf k (by omega) (by omega)
    · have lt : i < j-1 := by
        by_cases e : i=j-1
        · exact False.elim (ht (e ▸ hs))
        · omega
      have e : j-1+1=j := by omega
      have last := st (j-1) (by omega)
      rw [e] at last
      have back : Goes s (track w col j) (track w col (j-1)) := by
        rw [last]; exact backward _ _ _ _ ht
      have sub := complete_test H i (j-1) lt (by omega) s (goes_trans h back)
      obtain ⟨he,he'⟩ := one_run st H.1 (by omega) (by omega) sub
      have hcol := H.2.1 (j-1-1) (by omega)
      have e' : j-1-1+1=j-1 := by omega
      rw [e'] at hcol
      have neq := hcol (fun hw => ht (hw.symm.trans (sub _ (by omega) (by omega))))
      rw [he' lt] at neq
      rw [last,he] at h
      exact False.elim (mixed_right _ _ _ _ _ _ ht neq h)
  · by_cases e : i+1=j
    · subst j
      rw [st i hj] at h
      exact False.elim (wrong _ _ _ _ hs h)
    · have back : Goes s (track w col (i+1)) (track w col i) := by
        rw [st i (by omega)]; exact backward _ _ _ _ hs
      have sub := complete_test H (i+1) j (by omega) hj s (goes_trans back h)
      have he := (one_run st H.1 (by omega) hj sub).1
      have neq := H.2.1 i (by omega) (fun hw => hs (hw.trans (sub (i+1) (by omega) (by omega))))
      rw [he,st i (by omega)] at h
      exact False.elim (mixed_left _ _ _ _ _ _ hs neq h)
termination_by j-i
decreasing_by all_goals omega

theorem tests_iff (N w col) : WholeRuns N w col ↔ Admissible N w col (track w col) := by
  constructor
  · intro h; exact ⟨h.1,complete_test h⟩
  · intro h; exact ⟨h.1,to_turns h,fun i j hi hj d _ _ _ _ => h.2 i j hi hj d⟩

theorem minimum_whole_runs (N m w) :
    (∃ p, Embedded N m w p) ↔
    ∃ col, WholeRuns N w col ∧ mass (base N w col) ≤ m := by
  simp only [minimum_order,tests_iff]

#print axioms minimum_whole_runs
end ASMPath
