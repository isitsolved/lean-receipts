import Roll
namespace Orbit
open Cho
set_option linter.unusedVariables false
variable {s t : Board} {x y : Nat}
structure Mask (s : Board) where
  onSite : Nat → Bool
  off : ∀ i, i ∉ s → onSite i = false
def Mask.dom (m : Mask s) := s.sub m.onSite
def Mask.gaps (m : Mask s) := (s.l.filter (fun i => !(m.onSite i))).length
def Mask.small (m : Mask s) := 0 < m.gaps
@[ext] theorem Mask.ext {m n : Mask s} (h : ∀ i ∈ s, m.onSite i = n.onSite i) : m=n := by
  have a : m.onSite=n.onSite := by
    funext i; by_cases b : i ∈ s
    · exact h _ b
    · rw [m.off i b,n.off i b]
  cases m; cases n; congr
theorem Mask.inside (m : Mask s) (h : x ∈ m.dom) : x ∈ s := (sub_mem.mp h).1
@[simp] theorem Mask.mem (m : Mask s) : x ∈ m.dom ↔ m.onSite x=true := by
  apply Iff.intro (fun h => (sub_mem.mp h).2)
  intro h; exact sub_mem.mpr ⟨by by_cases b : x ∈ s; exact b; rw [m.off x b] at h; contradiction,h⟩
theorem Mask.length (m : Mask s) : m.dom.l.length + m.gaps = s.l.length := by
  change (s.l.filter m.onSite).length + (s.l.filter (fun i => !(m.onSite i))).length = _
  induction s.l with
  | nil => simp
  | cons i l ih => cases h : m.onSite i <;> simp [h] <;> omega
theorem Mask.lt (m : Mask s) (h : m.small) : m.dom.l.length < s.l.length := by
  have := m.length; unfold small at h; omega
theorem Mask.zero (m : Mask s) : m.gaps = 0 ↔ ∀ i ∈ s, m.onSite i=true := by
  simp only [gaps,List.length_eq_zero_iff,List.filter_eq_nil_iff,Bool.not_eq_true,Bool.not_eq_false' ]
  rfl
def Aligned (r : Spin s t) (m : Mask s) (n : Mask t) :=
  ∀ i ∈ s, n.onSite (r.f i)=m.onSite i
variable {r : Spin s t} {m : Mask s} {n : Mask t}
def Aligned.spin (h : Aligned r m n) : Spin m.dom n.dom := r.restrict h
theorem Aligned.gaps (h : Aligned r m n) : n.gaps=m.gaps := by
  have a := r.perm.length_eq
  have b := h.spin.perm.length_eq
  rw [List.length_map] at a b
  have := n.length; have := m.length; omega

def moving (p : Perm s) : Mask s :=
  ⟨fun i => decide (p.f i ≠ i),by intro i h; simp [p.off _ h]⟩
@[simp] theorem moving_mem {p : Perm s} : x ∈ (moving p).dom ↔ p.f x ≠ x := by
  rw [Mask.mem]; simp [moving]
def Clean (p : Perm s) := ∀ i ∈ s, p.f i ≠ i
def Der (s : Board) := {p : Perm s // Clean p}
theorem moving_clean {p : Perm s} : (moving p).gaps=0 ↔ Clean p := by
  rw [Mask.zero]; simp [moving,Clean]
theorem moving_align {p : Perm s} {q : Perm t} (h : Links r p q) :
    Aligned r (moving p) (moving q) := by
  intro i hi
  have u : r.f (p.f i)=r.f i ↔ p.f i=i :=
    ⟨fun a => r.inj (p.mem hi) hi a,fun a => by rw [a]⟩
  simp [moving,h _ hi,u]

def stripP (p : Perm s) (m : Mask s) (e : moving p=m) : Der m.dom := by
  subst m
  have ml (i : Nat) (hi : i ∈ (moving p).dom) : p.f i ∈ (moving p).dom := by
    have u := (moving p).inside hi
    exact moving_mem.mpr (fun k => moving_mem.mp hi (p.inj (p.mem u) u k))
  refine ⟨⟨p.f,bijPerm ml (fun _ a _ b => p.inj ((moving p).inside a) ((moving p).inside b)) ?_,?_⟩,
    fun _ h => (moving_mem (p:=p)).mp h⟩
  · intro j hj
    obtain ⟨i,u,rfl⟩ := p.pre ((moving p).inside hj)
    exact ⟨i,moving_mem.mpr (fun a => moving_mem.mp hj (congrArg p.f a)),rfl⟩
  · intro i hi; by_cases a : p.f i=i
    · exact a
    · exact False.elim (hi (moving_mem.mpr a))
theorem stripP_f (p : Perm s) (e : moving p=m) : (stripP p m e).val.f=p.f := by
  subst m; rfl

def putP (m : Mask s) (p : Der m.dom) : Perm s where
  f := p.val.f
  off := fun i h => p.val.off _ (fun b => h (m.inside b))
  perm := by
    have u (i : Nat) (h : i ∈ s) : p.val.f i ∈ s := by
      by_cases a : i ∈ m.dom
      · exact m.inside (p.val.mem a)
      · rwa [p.val.off _ a]
    apply bijPerm u
    · intro i hi j hj eq
      by_cases a : i ∈ m.dom <;> by_cases b : j ∈ m.dom
      · exact p.val.inj a b eq
      · rw [p.val.off _ b] at eq; exact False.elim (b (eq ▸ p.val.mem a))
      · rw [p.val.off _ a] at eq; exact False.elim (a (eq.symm ▸ p.val.mem b))
      · rwa [p.val.off _ a,p.val.off _ b] at eq
    · intro i hi
      by_cases a : i ∈ m.dom
      · obtain ⟨j,hj,b⟩ := p.val.pre a; exact ⟨j,m.inside hj,b⟩
      · exact ⟨i,hi,p.val.off _ a⟩

theorem putP_on (m : Mask s) (p : Der m.dom) : moving (putP m p)=m := by
  ext i hi
  by_cases a : i ∈ m.dom
  · simp [moving,putP,p.property i a,(m.mem.mp a)]
  · have h : m.onSite i=false := by simpa using a
    simp [moving,putP,p.val.off _ a,h]
end Orbit
