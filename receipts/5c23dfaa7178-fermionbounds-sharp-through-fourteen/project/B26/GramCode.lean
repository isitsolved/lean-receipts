import B26.IntegerEncoding
import Mathlib.Tactic.IntervalCases

/-!
# Checking blocks of symmetric tensor inequalities

Only the upper-left two-by-two subtable needs to be recorded once
the margins have been fixed. In this file the first two margins are
five, so each of the two rows of this corner has 21 possibilities.
-/

namespace B26.Color
open Finset

def fiveRow (d : ℕ) : Row := ⟨5,5,d⟩
def grid (d : ℕ) := tables (fiveRow d) (fiveRow d)

def Row.number (r : Row) := r.a + r.b*(13-r.b)/2
def Tab.number (t : Tab) := t.u.number + 21*t.v.number

lemma Row.number_lt (r : Row) (hr : r.size = 5) : r.number < 21 := by
  unfold size at hr
  have e : r.b ≤ 5 := by omega
  unfold number
  interval_cases r.b <;> omega

lemma Row.number_eq {r s : Row} (hr : r.size = 5) (hs : s.size = 5)
    (h : r.number = s.number) : r = s := by
  unfold size at hr hs
  have e : r.b ≤ 5 := by omega
  have f : s.b ≤ 5 := by omega
  unfold number at h
  apply Row.ext <;> interval_cases r.b <;> interval_cases s.b <;> omega

lemma Tab.corner_unique {t u : Tab} {d : ℕ}
    (ht : t ∈ grid d) (hu : u ∈ grid d)
    (h₀ : t.u.a = u.u.a) (h₁ : t.u.b = u.u.b)
    (h₂ : t.v.a = u.v.a) (h₃ : t.v.b = u.v.b) : t = u := by
  obtain ⟨rt,ct⟩ := mem_tables.mp ht
  obtain ⟨ru,cu⟩ := mem_tables.mp hu
  have e : t.u.size = u.u.size := congrArg Row.a (rt.trans ru.symm)
  have f : t.v.size = u.v.size := congrArg Row.b (rt.trans ru.symm)
  unfold Row.size at e f
  have a : t.u = u.u := Row.ext h₀ h₁ (by omega)
  have b : t.v = u.v := Row.ext h₂ h₃ (by omega)
  refine Tab.ext a b ?_
  rw [← ((Tab.cols_eq ..).mp ct).2.2, ← ((Tab.cols_eq ..).mp cu).2.2, a,b]

lemma Tab.number_inj {t u : Tab} {d : ℕ} (ht : t ∈ grid d) (hu : u ∈ grid d)
    (h : t.number = u.number) : t = u := by
  have rt := (mem_tables.mp ht).1
  have ru := (mem_tables.mp hu).1
  have et : t.u.size = 5 := congrArg Row.a rt
  have eu : u.u.size = 5 := congrArg Row.a ru
  have ft : t.v.size = 5 := congrArg Row.b rt
  have fu : u.v.size = 5 := congrArg Row.b ru
  have bt := Row.number_lt _ et
  have bu := Row.number_lt _ eu
  unfold Tab.number at h
  have e := Row.number_eq et eu (by omega)
  have f := Row.number_eq ft fu (by omega)
  exact corner_unique ht hu (congrArg Row.a e) (congrArg Row.b e)
    (congrArg Row.a f) (congrArg Row.b f)

def Coordinates (d : ℕ) (P : Poly Three) (w : ℕ → ℝ) : Prop :=
  ∀ t ∈ grid d, w t.number = realCoeff P t

theorem coordinates_exist (d : ℕ) (P : Poly Three) : ∃ w, Coordinates d P w := by
  classical
  let w : ℕ → ℝ := fun n =>
    ∑ u ∈ (grid d).toFinset, if u.number = n then realCoeff P u else 0
  refine ⟨w, fun t ht => ?_⟩
  unfold w
  rw [sum_eq_single_of_mem t (List.mem_toFinset.mpr ht),if_pos rfl]
  intro u hu e
  exact if_neg fun hu' => e (Tab.number_inj (List.mem_toFinset.mp hu) ht hu')

structure GramTest where
  weight : ℕ
  slots : Row
  vec : TestVec

def GramTest.valid (d : ℕ) (a : GramTest) : Bool :=
  a.vec.all fun v => decide (v.1.rows = a.slots ∧ v.1.cols = fiveRow d)

def GramTest.encode (a : GramTest) : Packed :=
  gramWith (·+·) 0 (fun t z => Packed.term t.number (↑a.weight * z)) a.vec

def blockCheck (d : ℕ) (l : List GramTest) (r : Packed) : Bool :=
  (l.all (GramTest.valid d)) && decide (sumWith (·+·) 0 l GramTest.encode = r)

lemma entry_mem_grid {d : ℕ} {b c x y z : Tab}
    (hb : b.cols = fiveRow d) (hc : c.cols = fiveRow d)
    (hx : x ∈ tables b.u c.u) (hy : y ∈ tables b.v c.v) (hz : z ∈ tables b.w c.w) :
    x+y+z ∈ grid d := by
  obtain ⟨rx,cx⟩ := mem_tables.mp hx
  obtain ⟨ry,cy⟩ := mem_tables.mp hy
  obtain ⟨rz,cz⟩ := mem_tables.mp hz
  rw [grid, mem_tables]
  simp only [Tab.rows_add, Tab.cols_add, rx, ry, rz, cx, cy, cz]
  exact ⟨hb,hc⟩

def PositiveCode (w : ℕ → ℝ) (p : Packed) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ Packed.Represents w p x

variable {P : Poly Three} {d : ℕ} {w : ℕ → ℝ}

lemma GramTest.positive (hp : Positive P) (hw : Coordinates d P w)
    {a : GramTest} (h : a.valid d = true) : PositiveCode w a.encode := by
  have ha : ∀ i ∈ a.vec, i.1.rows = a.slots ∧ i.1.cols = fiveRow d := by
    simpa [valid, List.all_eq_true] using h
  have nn := gram_nonneg hp a.slots a.vec (fun i hi => (ha i hi).1)
  refine ⟨_,mul_nonneg (Nat.cast_nonneg a.weight) nn,?_⟩
  unfold encode gramWith
  have distribute {α : Type} (l : List α) (f : α → ℝ) :
      (a.weight : ℝ) * sumWith (·+·) 0 l f =
        sumWith (·+·) 0 l (fun i => (a.weight : ℝ) * f i) := by
    induction l <;> simp_all only [sumWith, mul_zero, mul_add]
  rw [distribute]
  refine Packed.sumWith_rep fun i hi => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun j hj => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun x hx => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun y hy => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun z hz => ?_
  dsimp only
  rw [← hw _ (entry_mem_grid (ha i hi).2 (ha j hj).2 hx hy hz)]
  convert Packed.term_rep w (x+y+z).number
    ((a.weight : ℤ) * (i.2 * j.2 * (mixN x y z : ℤ))) using 1
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc]

lemma PositiveCode.add {a b : Packed} (h : PositiveCode w a) (k : PositiveCode w b) :
    PositiveCode w (a+b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨_,add_nonneg hx hy,ex.add ey⟩

lemma PositiveCode.sum {α : Type} {l : List α} {f : α → Packed}
    (h : ∀ i ∈ l, PositiveCode w (f i)) :
    PositiveCode w (sumWith (·+·) 0 l f) := by
  induction l with
  | nil => exact ⟨0,le_rfl,Packed.zero_rep _⟩
  | cons i l ih =>
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem block_nonneg (hp : Positive P) (hw : Coordinates d P w)
    {l : List GramTest} {r : Packed} (h : blockCheck d l r = true) :
    PositiveCode w r := by
  simp only [blockCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← h.2]
  exact PositiveCode.sum fun i hi => GramTest.positive hp hw (h.1 i hi)

end B26.Color
