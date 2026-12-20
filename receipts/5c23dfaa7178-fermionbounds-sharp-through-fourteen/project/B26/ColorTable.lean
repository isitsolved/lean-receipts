import B26.ColorMinor
import Mathlib.Tactic.FinCases

/-!
# Exponent tables for the three-color polynomial

The list of nonnegative integer tables with prescribed row and column
sums will be used both for expanding the polynomials and for constructing
symmetric tensor tests. Every table occurs exactly once.
-/

namespace B26.Color
open Finset

@[ext] structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

@[ext] structure Tab where
  u : Row
  v : Row
  w : Row
  deriving DecidableEq, Repr

def Row.get (r : Row) : Three → ℕ
  | 0 => r.a
  | 1 => r.b
  | 2 => r.c

def Row.ofFn (f : Three → ℕ) : Row := ⟨f 0, f 1, f 2⟩

@[simp] lemma Row.get_ofFn (f : Three → ℕ) : (ofFn f).get = f := by
  funext i
  fin_cases i <;> rfl

lemma Row.get_injective : Function.Injective get := by
  intro r s h
  exact Row.ext (congrFun h 0) (congrFun h 1) (congrFun h 2)

def Row.size (r : Row) := r.a + r.b + r.c

def Row.cap (x y : Row) := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c

instance : Zero Row := ⟨⟨0,0,0⟩⟩
instance : Add Row := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩⟩
instance : Sub Row := ⟨fun x y => ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩⟩
instance : Zero Tab := ⟨⟨0,0,0⟩⟩
instance : Add Tab := ⟨fun x y => ⟨x.u+y.u, x.v+y.v, x.w+y.w⟩⟩

@[simp] lemma Row.get_add (r s : Row) (i : Three) :
    (r+s).get i = r.get i + s.get i := by fin_cases i <;> rfl

@[simp] lemma Row.get_zero (i : Three) : (0 : Row).get i = 0 := by fin_cases i <;> rfl

@[simp] lemma Row.size_add (r s : Row) : (r+s).size = r.size + s.size := by
  change r.a+s.a+(r.b+s.b)+(r.c+s.c) = r.a+r.b+r.c+(s.a+s.b+s.c)
  omega

@[simp] lemma Row.size_zero : (0 : Row).size = 0 := rfl

@[simp] lemma Row.size_eq_zero {r : Row} : r.size = 0 ↔ r = 0 := by
  constructor
  · intro h
    unfold size at h
    exact Row.ext (show r.a = 0 by omega) (show r.b = 0 by omega) (show r.c = 0 by omega)
  · rintro rfl
    rfl

lemma Row.size_eq_sum (r : Row) : r.size = ∑ i, r.get i := by
  simp [Fin.sum_univ_succ, Row.get, Row.size, add_assoc]

def Tab.rows (t : Tab) : Row := ⟨t.u.size, t.v.size, t.w.size⟩
def Tab.cols (t : Tab) : Row := t.u + t.v + t.w
def Tab.entry (t : Tab) : Three → Three → ℕ
  | 0 => t.u.get
  | 1 => t.v.get
  | 2 => t.w.get

abbrev Index := (Three × Three) →₀ ℕ

noncomputable def Tab.key (t : Tab) : Index :=
  Finsupp.equivFunOnFinite.symm (Function.uncurry t.entry)

def Tab.unpack (m : Index) : Tab :=
  ⟨Row.ofFn (fun j => m (0,j)), Row.ofFn (fun j => m (1,j)), Row.ofFn (fun j => m (2,j))⟩

@[simp] lemma Tab.key_apply (t : Tab) (i j : Three) :
    t.key (i,j) = t.entry i j := rfl

@[simp] lemma Tab.unpack_key (t : Tab) : unpack t.key = t := rfl

@[simp] lemma Tab.key_unpack (m : Index) : (unpack m).key = m := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

lemma Tab.key_injective : Function.Injective key :=
  Function.LeftInverse.injective unpack_key

@[simp] lemma Tab.key_zero : (0 : Tab).key = 0 := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma Tab.key_add (t s : Tab) : (t+s).key = t.key + s.key := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma Tab.rows_add (t s : Tab) : (t+s).rows = t.rows + s.rows := by
  exact Row.ext (Row.size_add ..) (Row.size_add ..) (Row.size_add ..)

@[simp] lemma Tab.cols_add (t s : Tab) : (t+s).cols = t.cols + s.cols := by
  apply Row.get_injective
  funext j
  change ((t.u+s.u)+(t.v+s.v)+(t.w+s.w)).get j = (t.cols+s.cols).get j
  simp only [cols, Row.get_add]
  omega

@[simp] lemma Tab.rows_zero : (0 : Tab).rows = 0 := rfl
@[simp] lemma Tab.cols_zero : (0 : Tab).cols = 0 := rfl
@[simp] lemma Tab.cols_size (t : Tab) : t.cols.size = t.rows.size := by
  simp only [cols, Row.size_add]
  rfl

@[simp] lemma Tab.rows_eq_zero {t : Tab} : t.rows = 0 ↔ t = 0 := by
  constructor
  · intro e
    refine Tab.ext (Row.size_eq_zero.mp ?_) (Row.size_eq_zero.mp ?_) (Row.size_eq_zero.mp ?_)
    · exact congrArg Row.a e
    · exact congrArg Row.b e
    · exact congrArg Row.c e
  · rintro rfl
    rfl

lemma Tab.rows_get (t : Tab) (i : Three) : t.rows.get i = ∑ j, t.key (i,j) := by
  fin_cases i
  · exact t.u.size_eq_sum
  · exact t.v.size_eq_sum
  · exact t.w.size_eq_sum

lemma Tab.cols_get (t : Tab) (j : Three) : t.cols.get j = ∑ i, t.key (i,j) := by
  simp [cols, Fin.sum_univ_succ, Tab.entry, add_assoc]

private lemma nodup_by_key {α β : Type} {l : List α} {f : α → List β}
    (h : l.Nodup) (g : β → α) (one : ∀ a ∈ l, (f a).Nodup)
    (key : ∀ a b, b ∈ f a → g b = a) : (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨one, h.pairwise_of_forall_ne ?_⟩
  intro a _ a' _ ne
  exact List.disjoint_left.mpr fun {b} e e' => ne ((key a b e).symm.trans (key a' b e'))

/-- Fill one row, subject to the remaining column capacities. -/
def fills (n : ℕ) (x : Row) : List Row :=
  (List.range (min n x.a + 1)).flatMap fun a =>
    (List.range (min (n-a) x.b + 1)).flatMap fun b =>
      if n-a-b ≤ x.c then [⟨a,b,n-a-b⟩] else []

lemma fills_nodup (n : ℕ) (x : Row) : (fills n x).Nodup := by
  apply nodup_by_key List.nodup_range Row.a
  · intro a _
    apply nodup_by_key List.nodup_range Row.b
    · intro b _
      split <;> simp
    · intro b r hr
      split at hr <;> simp_all
  · intro a r hr
    obtain ⟨b,_,hr⟩ := List.mem_flatMap.mp hr
    split at hr <;> simp_all

@[simp] lemma mem_fills {r x : Row} {n : ℕ} :
    r ∈ fills n x ↔ r.size = n ∧ r.cap x := by
  simp only [fills, List.mem_flatMap, List.mem_range, Row.size, Row.cap]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    split at h
    · simp only [List.mem_singleton] at h
      subst r
      dsimp
      omega
    · simp at h
  · rintro ⟨e,ha,hb,hc⟩
    refine ⟨r.a,by omega,r.b,by omega,?_⟩
    rw [if_pos (by omega), List.mem_singleton]
    exact Row.ext rfl rfl (by dsimp; omega)

/-- Two rows determine the third. -/
def tables (r s : Row) : List Tab :=
  if r.size = s.size then
    (fills r.a s).flatMap fun u =>
      (fills r.b (s-u)).map fun v => ⟨u,v,s-u-v⟩
  else []

lemma tables_nodup (r s : Row) : (tables r s).Nodup := by
  unfold tables
  split
  · apply nodup_by_key (fills_nodup ..) Tab.u
    · intro u _
      exact (fills_nodup ..).map (fun _ _ h => congrArg Tab.v h)
    · intro u t ht
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
      rfl
  · simp

lemma Row.sub_spec (x y z : Row) :
    x + y = z ↔ x.cap z ∧ z - x = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases z with ⟨g,h,i⟩
  change (Row.mk (a+d) (b+e) (c+f) = ⟨g,h,i⟩) ↔
    (a ≤ g ∧ b ≤ h ∧ c ≤ i) ∧ Row.mk (g-a) (h-b) (i-c) = ⟨d,e,f⟩
  simp only [Row.mk.injEq]
  omega

lemma Tab.cols_eq (t : Tab) (s : Row) :
    t.cols = s ↔ t.u.cap s ∧ t.v.cap (s-t.u) ∧ s-t.u-t.v = t.w := by
  have e : t.cols = t.u + (t.v+t.w) := by
    apply Row.get_injective
    funext i
    simp [cols, add_assoc]
  rw [e, Row.sub_spec, eq_comm (a := s-t.u), Row.sub_spec]

@[simp] lemma mem_tables {t : Tab} {r s : Row} :
    t ∈ tables r s ↔ t.rows = r ∧ t.cols = s := by
  constructor
  · intro h
    unfold tables at h
    split at h
    next he =>
      obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨eu,cu⟩ := mem_fills.mp hu
      obtain ⟨ev,cv⟩ := mem_fills.mp hv
      have hs : (Tab.mk u v (s-u-v)).cols = s := (Tab.cols_eq ..).mpr ⟨cu,cv,rfl⟩
      refine ⟨Row.ext eu ev ?_,hs⟩
      have hh := (Tab.cols_size (Tab.mk u v (s-u-v)))
      rw [hs, ← he] at hh
      change r.a + r.b + r.c = u.size + v.size + (s-u-v).size at hh
      change (s-u-v).size = r.c
      omega
    next => simp at h
  · rintro ⟨rfl,rfl⟩
    obtain ⟨cu,cv,ew⟩ := (Tab.cols_eq ..).mp (rfl : t.cols = t.cols)
    rw [tables, if_pos t.cols_size.symm]
    exact List.mem_flatMap.mpr ⟨t.u, mem_fills.mpr ⟨rfl,cu⟩,
      List.mem_map.mpr ⟨t.v,mem_fills.mpr ⟨rfl,cv⟩,Tab.ext rfl rfl ew⟩⟩

end B26.Color
