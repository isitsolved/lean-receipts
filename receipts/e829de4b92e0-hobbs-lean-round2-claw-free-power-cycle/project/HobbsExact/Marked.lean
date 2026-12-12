import Std

/- Numerical core of the marked-cycle argument. All lengths and counts are
   natural numbers. No bound is imposed on the number of turns. -/
namespace HobbsExact.Marked

def Gap (m h q : Nat) : Prop :=
  ∀ j : Nat, 2 ≤ j → m ≤ 2^j → m+h-q < 2^j

theorem short_shapes {m h : Nat} (lo : 3 ≤ h) (hm : h ≤ m) (mh : m ≤ 2*h)
    (cap : m ≤ 16) (ok : Gap m h 0) :
    (m = 9 ∧ h = 5) ∨ (m = 9 ∧ h = 6) ∨ (m = 10 ∧ h = 5) := by
  have a := ok 2 (by decide)
  have b := ok 3 (by decide)
  have c := ok 4 (by decide)
  simp only [show (2:Nat)^2 = 4 from rfl, show (2:Nat)^3 = 8 from rfl,
    show (2:Nat)^4 = 16 from rfl] at a b c
  omega

/-- If a weight-ten cycle occurs, each of its arcs has even weight.
    Applied also to the cycle formed by the complementary arcs. -/
theorem no_shared_arc {c d a : Nat}
    (_hc : c = 9 ∨ c = 10) (hd : d = 9 ∨ d = 10) (ord : c ≤ d)
    (ha : 1 ≤ a) (path : a+5 ≤ c)
    (both : c+d-2*a = 9 ∨ c+d-2*a = 10 ∨ 17 ≤ c+d-2*a)
    (even₁ : d = 10 → a%2 = 0)
    (even₂ : c+d-2*a = 10 → (c-a)%2 = 0) : False := by
  omega

/-- An abstract sequence of arc changes. Each starting cycle satisfies
    the lifting gap and the bound on the number of unit chords. -/
inductive Flips : Nat → Nat → Prop where
  | done (m : Nat) : Flips m m
  | step {m h q m' last : Nat} (hw : m ≤ 2*h) (chords : 2*q ≤ h)
      (gap : Gap m h q) (jump : m' ≤ m+8) (avoid : ∀ j : Nat, 2 ≤ j → m' ≠ 2^j)
      (rest : Flips m' last) : Flips m last

theorem stay_below {m n j : Nat} (seq : Flips m n)
    (hj : 2 ≤ j) (large : 32 ≤ 2^j) (start : m < 2^j) : n < 2^j := by
  induction seq with
  | done => exact start
  | step hw chords gap jump avoid rest ih =>
    have hne := avoid j hj
    have := gap j hj (Nat.le_of_lt start)
    apply ih
    omega

theorem above16 {m : Nat} (h : 17 ≤ m) :
    ∃ j : Nat, 4 ≤ j ∧ 2^j < m ∧ m ≤ 2^(j+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : m = 16
    · subst m
      exact ⟨4, by decide, by decide, by decide⟩
    obtain ⟨j,hj,h1,h2⟩ := ih (by omega)
    by_cases more : m+1 ≤ 2^(j+1)
    · exact ⟨j,hj,by omega,more⟩
    · refine ⟨j+1,by omega,by omega,?_⟩
      rw [Nat.pow_succ 2 (j+1)]
      omega

theorem pow_mod14 (j : Nat) (hj : 1 ≤ j) :
    2^j % 14 = 2 ∨ 2^j % 14 = 4 ∨ 2^j % 14 = 8 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      decide
    have hc := ih (by omega)
    rw [Nat.pow_succ]
    omega

structure Turn where
  a : Nat
  m : Nat
  ell : Nat
  r : Nat
  u : Nat

namespace Turn

def Valid (t : Turn) : Prop :=
  1 ≤ t.a ∧ t.a ≤ 4 ∧ 9 ≤ t.m ∧ t.m ≤ 10 ∧ 3 ≤ t.ell ∧ 1 ≤ t.r ∧ t.u ≤ t.r

def Ordinary (prev : Nat) (t : Turn) : Prop :=
  t.Valid ∧ t.r ≤ 6 ∧ (t.a ≤ 2 ∨ (t.a = 3 ∧ prev = 1 ∧ t.r = 1))

/-- Start the list at the exceptional circle, or just before the long link. -/
def First (t : Turn) : Prop :=
  t.Valid ∧ (t.r ≤ 6 ∨ (7 ≤ t.r ∧ t.r ≤ 10 ∧ t.a ≤ 2))

def short (t : Turn) := t.a + 2*t.r - t.u
def long (t : Turn) := t.m - t.a + 2*t.r - t.u
def edges (t : Turn) := t.ell + t.r
def cap (t : Turn) := t.ell + (if t.a = 1 then 1 else 0) - 3
def lower (t : Turn) := t.long + t.edges - t.cap

theorem covered (t : Turn) : t.cap ≤ t.long + t.edges := by
  unfold cap long edges
  split <;> omega

theorem nonneg {t : Turn} {prev : Nat} (ok : Ordinary prev t) :
    2*t.short ≤ t.lower := by
  unfold Ordinary Valid at ok
  unfold lower long edges cap short
  split <;> omega

theorem first_cost {t : Turn} (ok : First t) :
    (2*t.short ≤ t.lower+6) ∧ (t.r = 1 → 2*t.short ≤ t.lower+1) := by
  unfold First Valid at ok
  unfold lower long edges cap short
  split <;> omega

/-- Once the previous link is not a single edge, a one-edge link here
    would cost five units, but at most three are available. -/
theorem ordinary_budget {t : Turn} {prev : Nat} (ok : Ordinary prev t)
    (hp : prev ≠ 1) (hn : t.lower ≤ 2*t.short+3) :
    t.r ≠ 1 ∧ t.short ≤ 14 ∧ 14 + 3*t.short ≤ 2*t.lower := by
  unfold Ordinary Valid at ok
  unfold lower long edges cap short at *
  split at hn <;> split <;> omega
end Turn

def total (f : Turn → Nat) (ts : List Turn) : Nat := (ts.map f).sum

@[simp] theorem total_cons (f : Turn → Nat) (t : Turn) (ts : List Turn) :
    total f (t::ts) = f t + total f ts := by simp [total]

def OrdinaryTail (prev : Nat) : List Turn → Prop
  | [] => True
  | t :: ts => t.Ordinary prev ∧ OrdinaryTail t.r ts

open Turn

theorem all_lower (ts : List Turn) :
    total lower ts + total cap ts = total long ts + total edges ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [total_cons]
    have h := t.covered
    unfold Turn.lower at *
    omega

theorem tail_nonneg {prev : Nat} {ts : List Turn} (reg : OrdinaryTail prev ts) :
    2*total short ts ≤ total lower ts := by
  induction ts generalizing prev with
  | nil => simp [total]
  | cons t ts ih =>
    rw [OrdinaryTail] at reg
    simp only [total_cons]
    have h := nonneg reg.1
    have k := ih reg.2
    omega

theorem tail_budget {prev : Nat} {ts : List Turn} (reg : OrdinaryTail prev ts)
    (hprev : prev ≠ 1) (upper : total lower ts ≤ 2*total short ts+3) :
    total short ts ≤ 14*ts.length ∧
    14*ts.length + 3*total short ts ≤ 2*total lower ts := by
  induction ts generalizing prev with
  | nil => simp [total]
  | cons t ts ih =>
    rw [OrdinaryTail] at reg
    simp only [total_cons, List.length_cons] at upper ⊢
    have h := nonneg reg.1
    have k := tail_nonneg reg.2
    obtain ⟨hr,hu,hv⟩ := ordinary_budget reg.1 hprev (by omega)
    obtain ⟨hi,hj⟩ := ih reg.2 hr (by omega)
    omega

/-- One turn is set aside. Its deficit is at most six, so the
    rest of the chain has only three units to spare. -/
theorem impossible_at_scale {t : Turn} {ts : List Turn} {p : Nat}
    (exception : t.First) (reg : OrdinaryTail t.r ts)
    (modulus : p%14 = 2 ∨ p%14 = 4 ∨ p%14 = 8)
    (hsmall : p < total short (t::ts))
    (hbig : total lower (t::ts) < 2*p) : False := by
  simp only [total_cons] at hsmall hbig
  obtain ⟨hd,he⟩ := first_cost exception
  have hn := tail_nonneg reg
  have hr : t.r ≠ 1 := by intro eq; have := he eq; omega
  obtain ⟨hs,hb⟩ := tail_budget reg hr (by omega)
  clear reg hn hr hd he
  unfold First Valid at exception
  change p < t.a + 2*t.r - t.u + total short ts at hsmall
  have hbound : t.lower = t.long + t.edges - t.cap := rfl
  rw [hbound] at hbig
  clear hbound
  unfold long edges cap at hbig
  have loc : p/14 ≤ ts.length ∨ p/14 = ts.length+1 ∨ ts.length+2 ≤ p/14 := by omega
  rcases loc with e|e|e <;> split at hbig <;> omega

/-- If a closed chain with the specified geometry existed, at least one
    of its lifts would contain a power of two. The input bound on chords
    is the geometric estimate (E1), not assumed for all graphs. -/
theorem no_chain {t : Turn} {ts : List Turn} {q : Nat}
    (exception : t.First) (reg : OrdinaryTail t.r ts)
    (large : 17 ≤ total short (t::ts))
    (changes : Flips (total short (t::ts)) (total long (t::ts)))
    (chordBound : q ≤ total cap (t::ts))
    (finalGap : Gap (total long (t::ts)) (total edges (t::ts)) q)
    (startAvoid : ∀ j : Nat, 2 ≤ j → total short (t::ts) ≠ 2^j) : False := by
  obtain ⟨j,hj,h₁,h₂⟩ := above16 large
  have hge : 32 ≤ 2^(j+1) := by
    have : 2^5 ≤ (2:Nat)^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  have hne := startAvoid (j+1) (by omega)
  have h₃ := stay_below changes (by omega : 2 ≤ j+1) hge (by omega)
  have h₄ := finalGap (j+1) (by omega) (Nat.le_of_lt h₃)
  apply impossible_at_scale exception reg (pow_mod14 j (by omega)) h₁
  have heq := all_lower (t::ts)
  rw [Nat.pow_succ] at h₄
  omega

end HobbsExact.Marked
#print axioms HobbsExact.Marked.no_chain
