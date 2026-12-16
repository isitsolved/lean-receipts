import Padding
namespace Orbit
set_option linter.unusedVariables false
variable {s t : Board} {i j k : Nat} {m : Mask s} {n : Mask t}
def Good (s : Board) (w : Word) (f : List Nat) :=
  ∀ i (hi : i < f.length), 0 < f[i] ∧ f[i] < freq s w (i+1)
structure Paint (s : Board) where
  w : Word
  f : List Nat
  off : ∀ i, i ∉ s → w i = 0
  bound : ∀ i ∈ s, w i ≤ f.length
  good : Good s w f
@[ext] theorem Paint.ext {p q : Paint s} (h : ∀ i ∈ s, p.w i=q.w i) (e : p.f=q.f) : p=q := by
  have a : p.w=q.w := by
    funext i; by_cases b : i ∈ s
    · exact h _ b
    · rw [p.off _ b,q.off _ b]
  cases p; cases q; congr
def Paint.wt (c : Paint s) := (c.f.sum:Int)
def Paint.des (c : Paint s) (i j : Nat) := e (c.w j) (c.w i)
def Dense (c : Paint s) := ∀ i ∈ s, c.w i ≠ 0
def Core (s : Board) := {c : Paint s // Dense c}
def colored (c : Paint s) : Mask s :=
  ⟨fun i => decide (c.w i ≠ 0),by intro i h; simp [c.off _ h]⟩
@[simp] theorem colored_mem {c : Paint s} : i ∈ (colored c).dom ↔ c.w i ≠ 0 := by
  rw [Mask.mem]; simp [colored]
theorem colored_dense {c : Paint s} : (colored c).gaps=0 ↔ Dense c := by
  rw [Mask.zero]; simp [colored,Dense]
def Echo (r : Spin s t) (p : Paint s) (q : Paint t) := p.f=q.f ∧ Same r p.w q.w
theorem colored_align {r : Spin s t} {p : Paint s} {q : Paint t} (h : Echo r p q) :
    Aligned r (colored p) (colored q) := by
  intro i hi; simp [colored,h.2 _ hi]
theorem gapsFreq (c : Paint s) : (colored c).gaps=freq s c.w 0 := by
  unfold Mask.gaps freq colored
  induction s.l with
  | nil => simp
  | cons i l ih => by_cases b : c.w i=0 <;> simp [b] at ih ⊢ <;> omega
theorem subFreq (m : Mask s) (w : Word) (h : ∀ i, i ∉ m.dom → w i=0)
    (j : Nat) : freq m.dom w (j+1) = freq s w (j+1) := by
  change ((s.l.filter m.onSite).map w).count (j+1) = _
  unfold freq
  induction s.l with
  | nil => simp
  | cons i l ih =>
    cases a : m.onSite i
    · have b := h i (by simp [a])
      simp [a,b,ih]
    · simp [a,List.count_cons,ih]

def stripC (c : Paint s) (m : Mask s) (a : colored c=m) : Core m.dom := by
  subst m
  have off (i : Nat) (h : i ∉ (colored c).dom) : c.w i=0 := by rw [colored_mem] at h; simpa using h
  exact ⟨⟨c.w,c.f,off,fun i h => c.bound _ ((colored c).inside h),
    by intro i hi; rw [subFreq _ _ off]; exact c.good _ hi⟩,fun i h => (colored_mem (c:=c)).mp h⟩
theorem stripC_w (p : Paint s) (a : colored p=m) : (stripC p m a).val.w=p.w := by subst m; rfl
theorem stripC_f (p : Paint s) (a : colored p=m) : (stripC p m a).val.f=p.f := by subst m; rfl

def putC (m : Mask s) (c : Core m.dom) : Paint s where
  w := c.val.w
  f := c.val.f
  off := fun i h => c.val.off i (fun b => h (m.inside b))
  bound := by
    intro i hi; by_cases a : i ∈ m.dom
    · exact c.val.bound _ a
    · simp [c.val.off _ a]
  good := by intro i hi; rw [← subFreq m _ c.val.off]; exact c.val.good _ hi
theorem putC_on (m : Mask s) (p : Core m.dom) : colored (putC m p)=m := by
  ext i hi
  by_cases a : i ∈ m.dom
  · simp [colored,putC,p.property i a,(m.mem.mp a)]
  · have h : m.onSite i=false := by simpa using a
    simp [colored,putC,p.val.off _ a,h]
theorem putC_echo {r : Spin s t} (a : Aligned r m n) {p : Core m.dom} {q : Core n.dom} :
    Echo r (putC m p) (putC n q) ↔ Echo a.spin p.val q.val := by
  constructor
  · exact fun h => ⟨h.1,fun i hi => h.2 i (m.inside hi)⟩
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro i hi
    by_cases b : i ∈ m.dom
    · exact h _ b
    · have c : r.f i ∉ n.dom := by rw [n.mem,a _ hi]; exact mt m.mem.mpr b
      change q.val.w (r.f i)=p.val.w i
      rw [p.val.off _ b,q.val.off _ c]
end Orbit
