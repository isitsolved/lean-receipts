import Reroot
namespace Orbit
set_option linter.unusedVariables false
variable {s t : Board} {c : Paint s} {i j k : Nat}
def riseW (s : Board) (w : Word) := clip s (fun i => w i+1)
def fallW (w : Word) : Word := fun i => w i-1
theorem riseFreq (s : Board) (w : Word) (i : Nat) :
    freq s (riseW s w) (i+1)=freq s w i :=
  freq_map _ _ Nat.succ _ _ (by simp)
theorem fallFreq (c : Paint s) (h : Dense c) (i : Nat) :
    freq s (fallW c.w) i=freq s c.w (i+1) := by
  have a : fallW c.w=clip s ((fun j => j-1) ∘ c.w) := by
    funext j; by_cases b : j ∈ s
    · simp [fallW,clip,b]
    · simp [fallW,clip,b,c.off _ b]
  rw [a]; apply freq_map
  intro j hj; have := h _ hj; omega
def addMark (c : Paint s) (k : Nat) (u : 0 < k) (v : k < (colored c).gaps) : Paint s where
  w := riseW s c.w
  f := k :: c.f
  off := by intro i hi; simp [riseW,clip,hi]
  bound := by intro i hi; simpa [riseW,clip,hi] using c.bound i hi
  good := by
    intro i hi; rw [riseFreq]
    cases i with
    | zero => rw [gapsFreq] at v; exact ⟨u,v⟩
    | succ i => exact c.good i (by simpa using hi)
theorem addDense {u v} : Dense (addMark c k u v) := by
  intro i hi; simp [addMark,riseW,clip,hi]
theorem addDes {u v} (h : Edge s i j) :
    (addMark c k u v).des i j=c.des i j := by
  simp [Paint.des,e,addMark,riseW,clip,h.1,h.2.1]

def peel (c : Paint s) (h : Dense c) (f : List Nat) (a : c.f=k::f) : Paint s where
  w := fallW c.w
  f := f
  off := by intro i hi; simp [fallW,c.off _ hi]
  bound := by
    intro i hi; have u := c.bound i hi
    rw [a,List.length_cons] at u; unfold fallW; omega
  good := by
    intro i hi; rw [fallFreq c h]
    have g := c.good
    rw [a] at g
    exact g (i+1) (by simpa using hi)
theorem peelGood {f : List Nat} (h : Dense c) (a : c.f=k::f) :
    0 < k ∧ k < (colored (peel c h f a)).gaps := by
  rw [gapsFreq]; change _ ∧ k < freq s (fallW c.w) 0
  rw [fallFreq c h]
  have g := c.good
  rw [a] at g; exact g 0 (by simp)
theorem rebuild {f : List Nat} (h : Dense c) (a : c.f=k::f) :
    addMark (peel c h f a) k (peelGood h a).1 (peelGood h a).2=c := by
  refine Paint.ext ?_ a.symm
  intro i hi
  simp [addMark,peel,riseW,clip,fallW,hi,Nat.sub_add_cancel (show 1≤c.w i by have := h _ hi; omega)]
theorem addWt {u v} : (addMark c k u v).wt=c.wt+k := by
  simp [Paint.wt,addMark]; omega

def bonus (b : Bool) (n : Nat) : Int := if b then n else 0
def level (b : Bool) (c : Paint s) := c.wt+bonus b (colored c).gaps
abbrev Slot (s : Board) (b : Bool) (j : Int) := {c : Paint s // level b c=j}
structure Head (s : Board) (b : Bool) (j : Int) where
  base : Paint s
  k : Nat
  pos : 0 < (colored base).gaps
  valid : (0 < k ∧ k < (colored base).gaps) ∨ k = (if b then (colored base).gaps else 0)
  wt : base.wt + k = j
variable {b : Bool} {z : Int}
@[ext] theorem Head.ext {p q : Head s b z} (a : p.base=q.base) (h : p.k=q.k) : p=q := by
  cases p; cases q; congr
def pack (p : Head s b z) : Slot s b z :=
  if h : 0 < p.k ∧ p.k < (colored p.base).gaps then
    ⟨addMark p.base p.k h.1 h.2,by
      unfold level; rw [addWt,colored_dense.mpr addDense]; simpa [bonus] using p.wt⟩
  else ⟨p.base,by
    have := p.wt; rw [p.valid.resolve_left h] at this
    cases b <;> simpa [level,bonus] using this⟩

theorem pack_des (p : Head s b z) (h : Edge s i j) :
    (pack p).val.des i j=p.base.des i j := by
  unfold pack; split
  · rename_i u; exact addDes (u:=u.1) (v:=u.2) h
  · rfl

theorem pack_inj {p q : Head s b z} (eq : pack p=pack q) : p=q := by
  have h := congrArg Subtype.val eq
  unfold pack at h
  split at h <;> split at h
  · have f := congrArg Paint.f h
    have w := congrArg Paint.w h
    simp only [addMark,List.cons.injEq] at f w
    refine Head.ext (Paint.ext ?_ f.2) f.1
    intro i hi
    simpa [riseW,clip,hi] using congrFun w i
  · rename_i u v; change addMark p.base p.k u.1 u.2 = q.base at h
    have e : Dense q.base := by rw [← h]; exact addDense
    have := colored_dense.mpr e; have := q.pos; omega
  · rename_i u v; change p.base = addMark q.base q.k v.1 v.2 at h
    have e : Dense p.base := by rw [h]; exact addDense
    have := colored_dense.mpr e; have := p.pos; omega
  · change p.base=q.base at h
    apply Head.ext h
    have a := p.wt; have := q.wt; rw [h] at a; omega
end Orbit
