import Std

/-!
# Finite bookkeeping between ordered unit-circle extraction and expander selection

Only arithmetic, ordered-label and finite-pattern lemmas. No geometric realization,
curve estimate, sweep or expander is assumed as a theorem here.
-/

namespace Erdos104.M2
set_option autoImplicit false

abbrev Row (V : Type) := V × V × V
variable {V : Type}
def Has (t : Row V) (x : V) := x=t.1 ∨ x=t.2.1 ∨ x=t.2.2
def Tags (c : V → Fin 3) (t : Row V) :=
  c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2
def InRow (H : V → V → V → Prop) (t : Row V) := H t.1 t.2.1 t.2.2

def slot (t : Row V) (a : Fin 3) : V :=
  if a = 0 then t.1 else if a=1 then t.2.1 else t.2.2

theorem distinct {c : V → Fin 3} {t : Row V} (h : Tags c t) :
    t.1≠t.2.1 ∧ t.2.1≠t.2.2 ∧ t.1≠t.2.2 := by
  rcases h with ⟨a,b,d⟩
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [e,b] at a
    contradiction
  · rw [e,d] at b
    contradiction
  · rw [e,d] at a
    contradiction

theorem slot_recovers {c : V → Fin 3} {t : Row V} {x : V}
    (h : Tags c t) (hx : Has t x) : slot t (c x) = x := by
  rcases h with ⟨a,b,d⟩
  rcases hx with rfl|rfl|rfl <;> simp [slot,a,b,d]

theorem one_per_role {c : V → Fin 3} {t : Row V} {x y : V}
    (h : Tags c t) (hx : Has t x) (hy : Has t y) (eq : c x = c y) : x = y :=
  (slot_recovers h hx).symm.trans ((congrArg (slot t) eq).trans (slot_recovers h hy))

/-- A direct interface to the fields .x, .y and .z of UnitCircleNetwork.Latin. -/
structure Rows (H : V → V → V → Prop) : Prop where
  x : ∀ {p p' q r}, H p q r → H p' q r → p = p'
  y : ∀ {p q q' r}, H p q r → H p q' r → q = q'
  z : ∀ {p q r r'}, H p q r → H p q r' → r = r'

variable {H : V → V → V → Prop}
theorem same_AB (lat : Rows H) {s t : Row V} (hs : InRow H s) (ht : InRow H t)
    (a : s.1=t.1) (b : s.2.1=t.2.1) : s=t := by
  unfold InRow at hs ht
  rw [a,b] at hs
  exact Prod.ext a (Prod.ext b (lat.z hs ht))

theorem slots_determine (lat : Rows H) {s t : Row V} (hs : InRow H s)
    (ht : InRow H t) {a b : Fin 3} (ne : a≠b)
    (u : slot s a=slot t a) (v : slot s b=slot t b) : s=t := by
  have h₀ : s.1 = t.1 ∨ (a≠0 ∧ b≠0) := by
    by_cases i : a=0
    · exact Or.inl (by simpa [slot,i] using u)
    by_cases j : b=0
    · exact Or.inl (by simpa [slot,j] using v)
    exact Or.inr ⟨i,j⟩
  have h₁ : s.2.1 = t.2.1 ∨ (a≠1 ∧ b≠1) := by
    by_cases i : a=1
    · exact Or.inl (by simpa [slot,i] using u)
    by_cases j : b=1
    · exact Or.inl (by simpa [slot,j] using v)
    exact Or.inr ⟨i,j⟩
  have h₂ : s.2.2 = t.2.2 ∨ (a≠2 ∧ b≠2) := by
    by_cases i : a=2
    · exact Or.inl (by simpa [slot,i] using u)
    by_cases j : b=2
    · exact Or.inl (by simpa [slot,j] using v)
    exact Or.inr ⟨i,j⟩
  rcases h₀ with x|x
  · rcases h₁ with y|y
    · exact same_AB lat hs ht x y
    · have z := h₂.resolve_right (by omega)
      unfold InRow at hs ht
      rw [x,z] at hs
      exact Prod.ext x (Prod.ext (lat.y hs ht) z)
  · have y := h₁.resolve_right (by omega)
    have z := h₂.resolve_right (by omega)
    unfold InRow at hs ht
    rw [y,z] at hs
    exact Prod.ext (lat.x hs ht) (Prod.ext y z)

theorem unique (lat : Rows H) {s t : Row V} {c : V → Fin 3}
    (hs : InRow H s) (ht : InRow H t) (us : Tags c s) (ut : Tags c t)
    {x y : V} (ne : x≠y)
    (xs : Has s x) (ys : Has s y) (xt : Has t x) (yt : Has t y) : s=t :=
  slots_determine lat hs ht (fun eq => ne (one_per_role us xs ys eq))
    ((slot_recovers us xs).trans (slot_recovers ut xt).symm)
    ((slot_recovers us ys).trans (slot_recovers ut yt).symm)

/-- Denominator loss for two families of records deleted first. There
is no floor or repeated count for the role-selection step. -/
theorem survivors {D n r a b s : Nat}
    (dense : n^2 < D*r) (covered : r ≤ s + a + b)
    (first : (4*D)*a ≤ n^2) (second : (4*D)*b ≤ n^2) :
    n^2 < (2*D)*s := by
  rw [Nat.mul_assoc] at first second ⊢
  have bound := Nat.mul_le_mul_left D covered
  rw [Nat.left_distrib,Nat.left_distrib] at bound
  omega

/-- Special case: the one aggregate of deleted rows costs at most half. -/
theorem survivors_one {D n r a s : Nat}
    (dense : n^2 < D*r) (covered : r ≤ s + a)
    (loss : (2*D)*a ≤ n^2) : n^2 < (2*D)*s := by
  rw [Nat.mul_assoc] at loss ⊢
  have bound := Nat.mul_le_mul_left D covered
  rw [Nat.left_distrib] at bound
  omega

theorem density {k m h D : Nat} (cap : m ≤ 2*k) (low : k^2 ≤ (3672*D)*h) :
    m^2 ≤ (14688*D)*h := by
  have a := Nat.pow_le_pow_left cap 2
  rw [Nat.mul_pow] at a
  rw [Nat.mul_assoc] at low ⊢
  exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left 4 low) (by rw [←Nat.mul_assoc]; exact Nat.le_refl _))

theorem positive {k h D : Nat} (hk : 0 < k) (low : k^2 ≤ (3672*D)*h) : 0<h :=
  Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos hk) low)

/-- k grows linearly with the requested point count. -/
theorem scale {k m h D j : Nat} (hd : 0<D)
    (lo : (128*D)*(j+1) ≤ k) (low : k^2 ≤ (3672*D)*h) (upper : h ≤ m^2) :
    j+1 ≤ m := by
  have cap : 3672*D ≤ (128*D)^2 := by
    rw [Nat.mul_pow]
    have h₁ : D ≤ D^2 := by
      rw [Nat.pow_two]
      simpa using Nat.mul_le_mul_left D hd
    exact Nat.mul_le_mul (by decide) h₁
  have top := Nat.le_trans (Nat.pow_le_pow_left lo 2)
    (Nat.le_trans low (Nat.mul_le_mul cap upper))
  rw [Nat.mul_pow] at top
  have sq := Nat.le_of_mul_le_mul_left top (Nat.pow_pos (Nat.mul_pos (by decide) hd))
  exact Nat.le_of_not_lt (fun h => (Nat.not_lt.mpr sq) (Nat.pow_lt_pow_left h (by decide)))

/-- A finite pattern recurs at arbitrarily late simultaneous avoidance
stages. No sequence of unrelated infinite subsequences is intersected. -/
theorem one_pattern {A : Type} (ps : List A) (R : A → Nat → Prop)
    (h : ∀ n, ∃ t∈ps, R t n) : ∃ t∈ps, ∀ n, ∃ j, n≤j ∧ R t j := by
  have aux (ts : List A) (h' : ∀ n, ∃ j, n≤j ∧ ∃ t∈ts, R t j) :
      ∃ t∈ts, ∀ n, ∃ j, n≤j ∧ R t j := by
    induction ts with
    | nil =>
      obtain ⟨_,_,t,v,_⟩ := h' 0
      exact False.elim (List.not_mem_nil v)
    | cons u us ih =>
      by_cases live : ∀ n, ∃ j, n≤j ∧ R u j
      · exact ⟨u,List.mem_cons_self,live⟩
      have dead : ∃ n, ¬∃ j, n≤j ∧ R u j := Classical.not_forall.mp live
      obtain ⟨n,nd⟩ := dead
      have tail (m : Nat) : ∃ j, m≤j ∧ ∃ t∈us, R t j := by
        obtain ⟨j,b,t,v,r⟩ := h' (n+m)
        refine ⟨j,by omega,t,?_,r⟩
        rcases List.mem_cons.mp v with e|w
        · exact False.elim (nd ⟨j,by omega,e ▸ r⟩)
        · exact w
      obtain ⟨t,v,r⟩ := ih tail
      exact ⟨t,List.mem_cons_of_mem _ v,r⟩
  exact aux ps (fun n => ⟨n,Nat.le_refl _,h n⟩)

theorem all_prefixes {A : Type} (ps : List A) (R : A → Nat → Prop)
    (h : ∀ n, ∃ t∈ps, R t n)
    (mono : ∀ t i j, i≤j → R t j → R t i) :
    ∃ t∈ps, ∀ n, R t n := by
  obtain ⟨t,ht,a⟩ := one_pattern ps R h
  refine ⟨t,ht,fun n => ?_⟩
  obtain ⟨j,l,r⟩ := a n
  exact mono t n j l r

/-- For arbitrary index type I, pass to increasing output indices and
strictly increasing parent sizes. M3 does not promise increasing idx. -/
theorem refine_sizes (size : Nat → Nat) (h : ∀ n, n≤size n) :
    ∃ f : Nat → Nat, (∀ n,n≤f n) ∧
      (∀ n, f n < f (n+1)) ∧ (∀ n,size (f n)<size (f (n+1))) := by
  let f : Nat → Nat := Nat.rec 0 (fun _ t => size t + 1)
  refine ⟨f,?_,?_,?_⟩
  · intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      change n+1≤size (f n)+1
      exact Nat.succ_le_succ (Nat.le_trans ih (h _))
  · intro n
    exact Nat.lt_succ_of_le (h (f n))
  · intro n
    exact h (size (f n)+1)

/-- A single branch of the finite-pigeonhole lemma, indexed in the
order of the actual samples rather than just by their sizes. -/
theorem refine_stages (R : Nat → Prop) (h : ∀ n, ∃ j, n≤j ∧ R j) :
    ∃ f : Nat → Nat, (∀ n,n≤f n) ∧ (∀ n, f n < f (n+1)) ∧ (∀ n,R (f n)) := by
  let g := fun n => Classical.choose (h n)
  have ok (n : Nat) : n ≤ g n ∧ R (g n) := Classical.choose_spec (h n)
  let f : Nat → Nat := Nat.rec (g 0) (fun _ t => g (t+1))
  refine ⟨f,?_,fun n => (ok (f n + 1)).1,?_⟩
  · intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (ok (f n+1)).1
  · intro n
    cases n with
    | zero => exact (ok 0).2
    | succ n => exact (ok (f n+1)).2


/-- Refine an arbitrary M3 selector with parent-size bound R*(i+1).
Both the output cursor and the selected input indices grow strictly. -/
theorem refine_idx (idx : Nat → Nat) (R : Nat)
    (h : ∀ n,n≤R*(idx n+1)) :
    ∃ f : Nat → Nat, (∀ n,n≤f n) ∧
      (∀ n,f n < f (n+1)) ∧ (∀ n,idx (f n)<idx (f (n+1))) := by
  let f : Nat → Nat := Nat.rec 0 (fun _ i => R*(idx i + 1)+1)
  have up (n : Nat) : f n < f (n+1) := Nat.lt_succ_of_le (h (f n))
  refine ⟨f,?_,up,?_⟩
  · intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (up n)
  · intro n
    apply Nat.lt_of_not_ge
    intro bad
    have down := Nat.mul_le_mul_left R (Nat.succ_le_succ bad)
    have o := Nat.le_trans (h (f (n+1))) down
    exact Nat.not_succ_le_self _ o

/-- The sole reordering, after M3 chooses an exceptional color. -/
def turn (p : Fin 3) (t : Row V) : Row V :=
  if p=0 then t else if p=1 then (t.2.1,t.2.2,t.1) else (t.2.2,t.1,t.2.1)

def undo (p : Fin 3) (v : Row V) : Row V :=
  if p=0 then v else if p=1 then (v.2.2,v.1,v.2.1) else (v.2.1,v.2.2,v.1)

def next (p : Fin 3) : Fin 3 := if p=0 then 1 else if p=1 then 2 else 0
def last (p : Fin 3) : Fin 3 := if p=0 then 2 else if p=1 then 0 else 1

theorem both_sparse (p : Fin 3) :
    p ≠ next p ∧ next p ≠ last p ∧ p ≠ last p := by
  have e : p=0 ∨ p=1 ∨ p=2 := by omega
  rcases e with rfl|rfl|rfl <;> decide

theorem undo_turn (p : Fin 3) (t : Row V) : undo p (turn p t) = t := by
  unfold undo turn
  split <;> try split
  all_goals rfl

theorem turn_undo (p : Fin 3) (t : Row V) : turn p (undo p t) = t := by
  unfold turn undo
  split <;> try split
  all_goals rfl

theorem has_undo (p : Fin 3) (t : Row V) (x : V) :
    Has (undo p t) x ↔ Has t x := by
  unfold Has undo
  split <;> try split
  all_goals simp only [or_comm,or_left_comm]

theorem turn_tags (p : Fin 3) {t : Row V} {c : V → Fin 3} (ready : Tags c t) :
    c (turn p t).1=p ∧ c (turn p t).2.1=next p ∧ c (turn p t).2.2=last p := by
  have e : p=0 ∨ p=1 ∨ p=2 := by omega
  rcases ready with ⟨x,y,z⟩
  rcases e with rfl|rfl|rfl <;> simp [turn,next,last,x,y,z]

abbrev Role (live : V → Prop) (c : V → Fin 3) (i : Fin 3) :=
  { x : V // live x ∧ c x=i }

def read (live : V → Prop) (c : V → Fin 3) (p : Fin 3)
    (x : Role live c p) (y : Role live c (next p)) (z : Role live c (last p)) : Row V :=
  undo p (x.val,y.val,z.val)

/-- Never enlarge to "all realizable triples"; decode to the literal
retained edge identifier and ask for its membership. -/
def shown (live : V → Prop) (c : V → Fin 3) (p : Fin 3) (kept : Row V → Prop)
    (x : Role live c p) (y : Role live c (next p)) (z : Role live c (last p)) : Prop :=
  kept (read live c p x y z)

theorem cover (live : V → Prop) (c : V → Fin 3) (p : Fin 3)
    {e : Row V} (ground : ∀ x, Has e x → live x) (colors : Tags c e) :
    ∃ (x : Role live c p) (y : Role live c (next p)) (z : Role live c (last p)),
      read live c p x y z=e := by
  obtain ⟨hx,hy,hz⟩ := turn_tags p colors
  have ok (x : V) (u : Has (turn p e) x) : live x := by
    apply ground
    have back := (has_undo p (turn p e) x).mpr u
    rw [undo_turn] at back
    exact back
  exact ⟨⟨_,ok _ (.inl rfl),hx⟩,⟨_,ok _ (.inr (.inl rfl)),hy⟩,
    ⟨_,ok _ (.inr (.inr rfl)),hz⟩,undo_turn p e⟩

def product {X Y : Type} (l : List X) (r : List Y) :=
  l.flatMap fun x => r.map fun y => (x,y)

theorem mem_product {X Y : Type} {l : List X} {r : List Y} {x : X} {y : Y}
    (a : x∈l) (b : y∈r) : (x,y) ∈ product l r :=
  List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨y,b,rfl⟩⟩

/- Deliberately follows the reversed physical enumeration of
UnitCircleNetwork.Spectral.recordCount, including the order of the test. -/
open Classical in
noncomputable def count {X Y Z : Type} (l : List X) (r : List Y) (s : List Z)
    (H : X → Y → Z → Prop) :=
  ((product s (product r l)).filter fun t => decide (H t.2.2 t.2.1 t.1)).length

theorem retained_count (live : V → Prop) (c : V → Fin 3) (p : Fin 3)
    (kept : Row V → Prop) (es : List (Row V)) (nd : es.Nodup)
    (valid : ∀ e∈es, kept e ∧ (∀ x, Has e x → live x) ∧ Tags c e)
    (l : List (Role live c p)) (r : List (Role live c (next p)))
    (s : List (Role live c (last p)))
    (allX : ∀ x, x∈l) (allY : ∀ y, y∈r) (allZ : ∀ z, z∈s) :
    es.length ≤ count l r s (shown live c p kept) := by
  classical
  let out := (product s (product r l)).filter fun t =>
    decide (shown live c p kept t.2.2 t.2.1 t.1)
  let decode := fun t : Role live c (last p) × Role live c (next p) × Role live c p =>
    read live c p t.2.2 t.2.1 t.1
  have sub : es ⊆ out.map decode := by
    intro e he
    obtain ⟨a,b,d⟩ := valid e he
    obtain ⟨x,y,z,g⟩ := cover live c p b d
    apply List.mem_map.mpr
    refine ⟨(z,y,x),List.mem_filter.mpr ⟨mem_product (allZ z)
      (mem_product (allY y) (allX x)),decide_eq_true ?_⟩,g⟩
    change kept (read live c p x y z)
    rw [g]
    exact a
  have result := nd.length_le_of_subset sub
  rw [List.length_map] at result
  exact result

theorem length_product {X Y : Type} (l : List X) (r : List Y) :
    (product l r).length = l.length * r.length := by
  induction l with
  | nil => simp [product]
  | cons x l ih =>
    change (r.map (fun y => (x,y)) ++ product l r).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- For *every* restriction, including incomplete induced subgraphs. -/
theorem square_bound (lat : Rows H) (es : List (Row V)) (W : List V)
    (nd : es.Nodup) (ok : ∀ e∈es, InRow H e ∧ e.1∈W ∧ e.2.1∈W) :
    es.length ≤ W.length^2 := by
  let f : Row V → V × V := fun e => (e.1,e.2.1)
  have n : (es.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
    intro a b ha hb ne eq
    exact ne (same_AB lat (ok a ha).1 (ok b hb).1 (congrArg (fun z : V × V => z.1) eq) (congrArg (fun z : V × V => z.2) eq))
  have sub : es.map f ⊆ product W W := by
    intro x hx
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hx
    exact mem_product (ok e h).2.1 (ok e h).2.2
  have bound := n.length_le_of_subset sub
  rwa [List.length_map,length_product,←Nat.pow_two] at bound

def liftRow {U : Type} (f : V → U) (e : Row V) : Row U :=
  (f e.1, f e.2.1, f e.2.2)

theorem relabel {U : Type} {R : U → U → U → Prop} (f : V → U) (g : U → V)
    (lat : Rows H) (ok : ∀ x y z, R x y z →
      H (g x) (g y) (g z) ∧ f (g x)=x ∧ f (g y)=y ∧ f (g z)=z) :
    Rows R where
  x := by
    intro x u y z a b
    obtain ⟨r,c,_⟩ := ok _ _ _ a
    obtain ⟨s,d,_⟩ := ok _ _ _ b
    exact c.symm.trans ((congrArg f (lat.x r s)).trans d)
  y := by
    intro x y u z a b
    obtain ⟨r,_,c,_⟩ := ok _ _ _ a
    obtain ⟨s,_,d,_⟩ := ok _ _ _ b
    exact c.symm.trans ((congrArg f (lat.y r s)).trans d)
  z := by
    intro x y z u a b
    obtain ⟨r,_,_,c⟩ := ok _ _ _ a
    obtain ⟨s,_,_,d⟩ := ok _ _ _ b
    exact c.symm.trans ((congrArg f (lat.z r s)).trans d)

/-- Finite enumeration; no counting of realizations, centers or coefficients.
Repeated letters and repeated words in this cover do no harm. -/
def words {U : Type} (alphabet : List U) : Nat → List (List U)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun a => (words alphabet n).map (List.cons a))

theorem mem_words {U : Type} {l s : List U} {n : Nat} (sub : s ⊆ l)
    (h : s.length ≤ n) : s ∈ words l n := by
  induction n generalizing s with
  | zero =>
    have a : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [a,words]
  | succ n ih =>
    cases s with
    | nil => exact List.mem_cons_self
    | cons a s =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      have tail : s ⊆ l := fun _ u => sub (List.mem_cons_of_mem _ u)
      exact ⟨a,sub List.mem_cons_self,List.mem_map.mpr
        ⟨s,ih tail (Nat.le_of_succ_le_succ h),rfl⟩⟩

abbrev Key := Nat × List (Row Nat)
def keys (b : Nat) : List Key :=
  let l := List.range b
  product (List.range (b+1)) (words (product l (product l l)) (b^2))

def table (q : Key) (x y z : Nat) := (x,y,z)∈q.2

structure Proper (q : Key) : Prop where
  nd : q.2.Nodup
  ground : ∀ e∈q.2,∀x, Has e x → x < q.1
  lat : Rows (table q)
  tags : ∃ c : Nat → Fin 3, ∀e∈q.2, Tags c e

/-- One inverse map for the entire ordered pattern. -/
structure Witness (q : Key) (g : Nat → V) (U : List V) (es : List (Row V)) : Prop where
  size : q.1 = U.length
  mem : ∀ i, i < q.1 → g i ∈ U
  inj : ∀ i j, i < q.1 → j < q.1 → g i=g j → i=j
  rows : q.2.map (liftRow g) = es

theorem Witness.transfer {q : Key} {g : Nat → V} {U : List V} {es : List (Row V)}
    (w : Witness q g U es) {e : Row Nat} (he : e∈q.2) :
    liftRow g e ∈ es := by
  rw [←w.rows]
  exact List.mem_map.mpr ⟨e,he,rfl⟩

/-- Encode each vertex once; the same inverse is used for all three
slots and for every ordered record within the fixed pattern. -/
theorem compress [DecidableEq V] (lat : Rows H) (U : List V) (es : List (Row V))
    (hU : ∃ x,x∈U) (nu : U.Nodup) (nd : es.Nodup) {b : Nat} (cap : U.length≤b)
    (c : V → Fin 3)
    (ok : ∀ e∈es, InRow H e ∧ Tags c e ∧ e.1∈U ∧ e.2.1∈U ∧ e.2.2∈U) :
    ∃ q∈keys b, Proper q ∧ q.2.length=es.length ∧ ∃g : Nat→V,Witness q g U es := by
  obtain ⟨a,_⟩ := hU
  let f : V → Nat := fun x => U.idxOf x
  let g : Nat → V := fun i => if h : i<U.length then U[i] else a
  have sm (x : V) (hx : x∈U) : f x < U.length := List.idxOf_lt_length_iff.mpr hx
  have atU (x : V) (hx : x∈U) : g (f x) = x := by
    unfold g
    rw [dif_pos (sm x hx)]
    exact List.getElem_idxOf (sm x hx)
  have atN (i : Nat) (hi : i<U.length) : f (g i) = i := by
    unfold g
    rw [dif_pos hi]
    exact nu.idxOf_getElem i hi
  let q : Key := (U.length, es.map (liftRow f))
  have back (e : Row V) (he : e∈es) : liftRow g (liftRow f e)=e := by
    obtain ⟨_,_,h,i,j⟩ := ok e he
    unfold liftRow
    simp only [atU _ h,atU _ i,atU _ j]
  have sz : q.2.length=es.length := List.length_map _
  have rep : Witness q g U es := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro i hi
      unfold g
      rw [dif_pos hi]
      exact List.getElem_mem _
    · intro i j hi hj eq
      exact (atN i hi).symm.trans ((congrArg f eq).trans (atN j hj))
    · change (es.map (liftRow f)).map (liftRow g) = _
      rw [List.map_map]
      exact (List.map_inj_left.mpr back).trans (List.map_id es)
  have ground (e : Row Nat) (he : e∈q.2) (x : Nat) (hx : Has e x) : x < q.1 := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,h,i,j⟩ := ok t ht
    rcases hx with rfl|rfl|rfl
    · exact sm _ h
    · exact sm _ i
    · exact sm _ j
  have labels : Proper q := by
    refine ⟨?_,ground,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
      intro x y hx hy ne eq
      exact ne ((back x hx).symm.trans ((congrArg (liftRow g) eq).trans (back y hy)))
    · apply relabel f g lat
      intro x y z r
      have m := ground (x,y,z) r
      exact ⟨(ok _ (rep.transfer r)).1,atN x (m x (.inl rfl)),
        atN y (m y (.inr (.inl rfl))),atN z (m z (.inr (.inr rfl)))⟩
    · exact ⟨c ∘ g,fun _ h => (ok _ (rep.transfer h)).2.1⟩
  have ee := square_bound lat es U nd (fun e he =>
    ⟨(ok e he).1,(ok e he).2.2.1,(ok e he).2.2.2.1⟩)
  refine ⟨q,?_,labels,sz,g,rep⟩
  apply mem_product (List.mem_range.mpr (Nat.lt_succ_of_le cap))
  apply mem_words _ (Nat.le_trans (Nat.le_of_eq sz) (Nat.le_trans ee (Nat.pow_le_pow_left cap 2)))
  intro e he
  have small (x : Nat) (h : Has e x) :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (ground e he x h) cap)
  exact mem_product (small _ (.inl rfl)) (mem_product (small _ (.inr (.inl rfl)))
    (small _ (.inr (.inr rfl))))

theorem Proper.upper {q : Key} (h : Proper q) : q.2.length ≤ q.1^2 := by
  have k := square_bound h.lat q.2 (List.range q.1) h.nd
    (fun e he => ⟨he,List.mem_range.mpr (h.ground _ he _ (.inl rfl)),
       List.mem_range.mpr (h.ground _ he _ (.inr (.inl rfl)))⟩)
  rwa [List.length_range] at k

def span (D i : Nat) := 128*D*(i+1)
structure Compressed (D i : Nat) (q : Key) : Prop extends Proper q where
  cap : q.1 ≤ 2*(span D i)
  low : (span D i)^2 ≤ (3672*D)*q.2.length

theorem Compressed.large {D i : Nat} {q : Key}
    (w : Compressed D i q) (hd : 0<D) : i+1 ≤ q.1 :=
  scale hd (Nat.le_refl _) w.low w.toProper.upper

theorem Compressed.dense {D i : Nat} {q : Key}
    (w : Compressed D i q) : q.1^2 ≤ (14688*D)*q.2.length :=
  density w.cap w.low

theorem Compressed.bounded {D i : Nat} {q : Key}
    (w : Compressed D i q) : q.1 ≤ (256*D)*(i+1) := by
  have h := w.cap
  unfold span at h
  rwa [←Nat.mul_assoc,←Nat.mul_assoc] at h

/-- Fixed D, i. The witnesses for different stages need not agree as
maps or point configurations. Only the literal label pattern is fixed. -/
theorem frequent {D i : Nat} (R : Key → Nat → Prop)
    (h : ∀ n, ∃ q∈keys (2*span D i), Compressed D i q ∧ R q n) :
    ∃ q, Compressed D i q ∧ ∃ f : Nat→Nat, (∀ n,n≤f n) ∧
      (∀ n, f n < f (n+1)) ∧ (∀ n,R q (f n)) := by
  obtain ⟨q,_,sel⟩ := one_pattern (keys (2*span D i))
    (fun t j => Compressed D i t ∧ R t j) h
  obtain ⟨_,_,c,_⟩ := sel 0
  refine ⟨q,c,refine_stages (R q) ?_⟩
  intro n
  obtain ⟨k,l,_,u⟩ := sel n
  exact ⟨k,l,u⟩

/-- A reindexing *after* erasure/restriction. In particular every tail
bound already true for all sufficiently large output indices is retained. -/
theorem chosen_idx {D : Nat} (q : Nat→Key)
    (good : ∀ i, Compressed D i (q i)) (idx : Nat→Nat)
    (large : ∀n,n≤(q (idx n)).1) :
    ∃ f : Nat→Nat, (∀ n,n≤f n) ∧
      (∀ n,f n < f (n+1)) ∧ (∀ n,idx (f n)<idx (f (n+1))) :=
  refine_idx idx (256*D) (fun n => Nat.le_trans (large n) (good (idx n)).bounded)

end Erdos104.M2
