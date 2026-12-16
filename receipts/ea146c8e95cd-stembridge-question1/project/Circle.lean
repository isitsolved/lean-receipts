import Wire
open Cho
namespace Orbit
set_option linter.unusedVariables false
abbrev Site := Nat
structure Board where
  l : List Nat
  nd : l.Nodup
instance : Membership Nat Board := ⟨fun s i => i ∈ s.l⟩
instance (s : Board) (i : Nat) : Decidable (i ∈ s) := inferInstanceAs (Decidable (i ∈ s.l))
variable {s t : Board} {i j k : Nat}
def e (i j : Nat) : Int := if i < j then 1 else 0
@[simp] theorem ee (i : Nat) : e i i = 0 := by simp [e]
theorem opp {i j : Nat} (h : i ≠ j) : e i j + e j i = 1 := by unfold e; split <;> split <;> omega
def Edge (s : Board) (i j : Nat) : Prop :=
  i ∈ s ∧ j ∈ s ∧ ∀ k ∈ s, e i k + e k j = e i j
theorem Edge.out (a : Edge s i j) (b : Edge s i k) : j = k := by
  have := a.2.2 _ b.2.1
  have := b.2.2 _ a.2.1
  by_cases h : j=k
  · exact h
  · have := opp h; omega
theorem Edge.inp (a : Edge s i k) (b : Edge s j k) : i = j := by
  have := a.2.2 _ b.1
  have := b.2.2 _ a.1
  by_cases h : i=j
  · exact h
  · have := opp h; omega

private theorem extreme (l : List Nat) (r : Nat → Nat → Prop)
    (tr : ∀ i j k, r i j → r j k → r i k)
    (tot : ∀ i j, r i j ∨ r j i) (ne : l ≠ []) :
    ∃ i ∈ l, ∀ k ∈ l, r i k := by
  classical
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have aa := (tot a a).elim id id
    by_cases h : l = []
    · subst l; exact ⟨a,by simp,by simpa using aa⟩
    obtain ⟨b,hb,hc⟩ := ih h
    rcases tot a b with ab|ba
    · exact ⟨a,by simp,by intro k hk; rcases List.mem_cons.mp hk with rfl|u
                          · exact aa
                          · exact tr a b k ab (hc k u)⟩
    · exact ⟨b,by simp [hb],by intro k hk; rcases List.mem_cons.mp hk with rfl|u
                               · exact ba
                               · exact hc k u⟩

theorem hasNext (hi : i ∈ s) : ∃ j, Edge s i j := by
  obtain ⟨j,hj,h⟩ := extreme s.l (fun j k => e i k + e k j = e i j)
    (by intro a b c; unfold e; grind)
    (by intro a b; unfold e; grind)
    (List.ne_nil_of_mem hi)
  exact ⟨j,hi,hj,h⟩
theorem hasPrev (hi : i ∈ s) : ∃ j, Edge s j i := by
  obtain ⟨j,hj,h⟩ := extreme s.l (fun j k => e j k + e k i = e j i)
    (by intro a b c; unfold e; grind)
    (by intro a b; unfold e; grind)
    (List.ne_nil_of_mem hi)
  exact ⟨j,hj,hi,h⟩
structure Spin (s t : Board) where
  f : Nat → Nat
  perm : (s.l.map f).Perm t.l
  pot : Nat → Int
  law : ∀ i ∈ s, ∀ j ∈ s, e (f i) (f j) = e i j + pot i - pot j

theorem injMap {f : Nat → Nat} (h : (s.l.map f).Perm t.l) (a : i ∈ s) (b : j ∈ s)
    (u : f i = f j) : i=j := by
  have v := h.symm.nodup t.nd
  suffices ∀ l : List Nat, (l.map f).Nodup → i ∈ l → j ∈ l → i=j from this _ v a b
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,List.mem_cons]
    grind
theorem Spin.mem (r : Spin s t) (h : i ∈ s) : r.f i ∈ t :=
  r.perm.mem_iff.mp (List.mem_map.mpr ⟨i,h,rfl⟩)
theorem Spin.pre (r : Spin s t) (h : i ∈ t) : ∃ j ∈ s, r.f j = i :=
  List.mem_map.mp (r.perm.mem_iff.mpr h)
theorem Spin.inj (r : Spin s t) (a : i ∈ s) (b : j ∈ s) (u : r.f i=r.f j) : i=j :=
  injMap r.perm a b u
theorem Spin.edge (r : Spin s t) (h : Edge s i j) : Edge t (r.f i) (r.f j) := by
  refine ⟨r.mem h.1,r.mem h.2.1,?_⟩
  intro k hk
  obtain ⟨a,ha,rfl⟩ := r.pre hk
  rw [r.law _ h.1 _ ha,r.law _ ha _ h.2.1,r.law _ h.1 _ h.2.1]
  have := h.2.2 _ ha; omega
def Spin.same (s : Board) : Spin s s :=
  ⟨id,by simp,fun _ => 0,by simp⟩

def Board.sub (s : Board) (p : Nat → Bool) : Board :=
  ⟨s.l.filter p,s.nd.filter _⟩
@[simp] theorem sub_mem {p : Nat → Bool} : i ∈ s.sub p ↔ i ∈ s ∧ p i = true :=
  List.mem_filter
theorem Spin.sub (r : Spin s t) {p q : Nat → Bool} (h : ∀ i ∈ s, q (r.f i)=p i) :
    ((s.sub p).l.map r.f).Perm (t.sub q).l := by
  have a := r.perm.filter q
  rw [List.filter_map, List.filter_congr (show ∀ i ∈ s.l, (q ∘ r.f) i = p i from h)] at a
  exact a
def Spin.restrict (r : Spin s t) {p q : Nat → Bool} (h : ∀ i ∈ s, q (r.f i)=p i) :
    Spin (s.sub p) (t.sub q) :=
  ⟨r.f,r.sub h,r.pot,fun i hi j hj => r.law _ (sub_mem.mp hi).1 _ (sub_mem.mp hj).1⟩

structure Perm (s : Board) where
  f : Nat → Nat
  perm : (s.l.map f).Perm s.l
  off : ∀ i, i ∉ s → f i = i
@[ext] theorem Perm.ext {p q : Perm s} (h : ∀ i ∈ s, p.f i=q.f i) : p=q := by
  have a : p.f=q.f := by
    funext i
    by_cases b : i ∈ s
    · exact h i b
    · rw [p.off i b,q.off i b]
  cases p; cases q; congr
theorem Perm.mem (p : Perm s) (h : i ∈ s) : p.f i ∈ s :=
  p.perm.mem_iff.mp (List.mem_map.mpr ⟨i,h,rfl⟩)
theorem Perm.inj (p : Perm s) (a : i ∈ s) (b : j ∈ s) (u : p.f i=p.f j) : i=j :=
  injMap p.perm a b u
theorem Perm.pre (p : Perm s) (h : i ∈ s) : ∃ j ∈ s, p.f j = i :=
  List.mem_map.mp (p.perm.mem_iff.mpr h)

def Perm.cost (p : Perm s) (hi : Bool) (i : Nat) :=
  if hi then 1 - e (p.f i) i else e i (p.f i)
def Perm.wt (p : Perm s) (hi : Bool) := (s.l.map (p.cost hi)).sum
def Perm.dex (p : Perm s) (hi : Bool) (i j : Nat) :=
  p.cost hi j + e (p.f j) (p.f i) - p.cost hi i - e j i
def Links (r : Spin s t) (p : Perm s) (q : Perm t) : Prop :=
  ∀ i ∈ s, q.f (r.f i)=r.f (p.f i)
theorem Links.cost {r : Spin s t} {p : Perm s} {q : Perm t} (a : Links r p q)
    (b : Bool) (h : i ∈ s) : q.cost b (r.f i) = p.cost b i + r.pot i - r.pot (p.f i) := by
  unfold Perm.cost
  rw [a _ h,r.law _ h _ (p.mem h),r.law _ (p.mem h) _ h]; split <;> omega
theorem Links.dex {r : Spin s t} {p : Perm s} {q : Perm t} (a : Links r p q)
    (b : Bool) (u : i ∈ s) (v : j ∈ s) : q.dex b (r.f i) (r.f j) = p.dex b i j := by
  unfold Perm.dex
  rw [a.cost _ u,a.cost _ v,a _ u,a _ v,r.law _ (p.mem v) _ (p.mem u),r.law _ v _ u]; omega
theorem bijPerm {s t : Board} {f : Nat → Nat}
    (mem : ∀ i ∈ s, f i ∈ t) (inj : ∀ i ∈ s, ∀ j ∈ s, f i=f j → i=j)
    (sur : ∀ i ∈ t, ∃ j ∈ s, f j=i) : (s.l.map f).Perm t.l := by
  have aux (l : List Nat) (a : l.Nodup) (b : ∀ i ∈ l, i ∈ s) : (l.map f).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.nodup_cons] at a
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih a.2 (fun i hi => b _ (List.mem_cons_of_mem _ hi))⟩
      intro h
      obtain ⟨j,hj,hf⟩ := List.mem_map.mp h
      exact a.1 ((inj j (b _ (by simp [hj])) x (b _ (by simp)) hf) ▸ hj)
  apply (List.perm_ext_iff_of_nodup (aux _ s.nd (fun _ a => a)) t.nd).mpr
  intro x; rw [List.mem_map]
  exact ⟨by rintro ⟨i,hi,rfl⟩; exact mem _ hi,sur _⟩
noncomputable def back (s : Board) (i : Nat) := if h : i ∈ s then (hasPrev h).choose else i
theorem back_ok (a : i ∈ s) : Edge s (back s i) i := by
  rw [back,dif_pos a]; exact (hasPrev a).choose_spec
noncomputable def forth (s : Board) (i : Nat) := if h : i ∈ s then (hasNext h).choose else i
theorem forth_ok (a : i ∈ s) : Edge s i (forth s i) := by
  rw [forth,dif_pos a]; exact (hasNext a).choose_spec
theorem fb (s : Board) (i : Nat) : forth s (back s i)=i := by
  by_cases a : i ∈ s
  · exact (forth_ok (back_ok a).1).out (back_ok a)
  · simp [back,forth,a]
theorem bf (s : Board) (i : Nat) : back s (forth s i)=i := by
  by_cases a : i ∈ s
  · exact (back_ok (forth_ok a).2.1).inp (forth_ok a)
  · simp [back,forth,a]

theorem back_cost (u : i ∈ s) (v : j ∈ s) :
    e (back s i) (back s j) = e i j + e (back s i) i - e (back s j) j := by
  by_cases h : i=j
  · subst j; simp
  have a := (back_ok u).2.2 _ v
  have b := (back_ok v).2.2 _ (back_ok u).1
  have c := opp h
  have d := opp (show back s i ≠ back s j from fun t => h ((back_ok u).out (t.symm ▸ back_ok v)))
  omega
end Orbit
