import Circle
namespace Orbit
set_option linter.unusedVariables false
theorem sumPerm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j
theorem zeroSum (l : List Nat) : (l.map (fun _ => (0:Int))).sum = 0 := by
  induction l <;> simp_all
open Cho
noncomputable section
variable {s t : Board} {i j : Nat}

def turn (s : Board) : Spin s s :=
  ⟨back s,bijPerm (fun _ h => (back_ok h).1)
    (fun i a j b h => (back_ok a).out (h.symm ▸ back_ok b))
    (fun i h => ⟨forth s i,(forth_ok h).2.1,bf _ _⟩),
    fun i => e (back s i) i,fun _ a _ b => back_cost a b⟩
def dec (p : Perm s) : Perm s :=
  ⟨back s ∘ p.f,by rw [← List.map_map]; exact (p.perm.map _).trans (turn s).perm,
    by intro i h; simp [p.off _ h,back,h]⟩
def inc (p : Perm s) : Perm s :=
  ⟨forth s ∘ p.f,by
    rw [← List.map_map]; apply (p.perm.map _).trans
    apply bijPerm (fun _ h => (forth_ok h).2.1)
    · intro i a j b h; exact (forth_ok a).inp (h.symm ▸ forth_ok b)
    · exact fun i h => ⟨back s i,(back_ok h).1,fb _ _⟩,
    by intro i h; simp [p.off _ h,forth,h]⟩
def shift (s : Board) : Iso (Perm s) (Perm s) :=
  ⟨dec,inc,by intro p; ext i; simp [dec,inc,fb],by intro p; ext i; simp [dec,inc,bf]⟩

theorem dec_cost (p : Perm s) (h : i ∈ s) :
    (dec p).cost true i = p.cost false i + (1 - e (back s (p.f i)) (p.f i)) := by
  have := (back_ok (p.mem h)).2.2 i h
  simp only [Perm.cost,dec,Function.comp_apply,if_true,Bool.false_eq_true,if_false]
  omega

theorem dec_dex (p : Perm s) (a : i ∈ s) (b : j ∈ s) :
    (dec p).dex true i j = p.dex false i j := by
  unfold Perm.dex
  rw [dec_cost _ a,dec_cost _ b]
  change _ + e (back s (p.f j)) (back s (p.f i)) - _ - _ = _
  rw [back_cost (p.mem b) (p.mem a)]
  omega

theorem Links.decMap {r : Spin s t} {p : Perm s} {q : Perm t} (a : Links r p q) :
    Links r (dec p) (dec q) := by
  intro i hi
  simp only [dec,Function.comp_apply,a i hi]
  exact (back_ok (r.mem (p.mem hi))).inp (r.edge (back_ok (p.mem hi)))

theorem sumPlus (l : List Nat) (f g : Nat → Int) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sumPoint (l : List Nat) (nd : l.Nodup) (h : i ∈ l) :
    (l.map (fun j => if i=j then (1:Int) else 0)).sum=1 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|u
    · have a : ∀ k ∈ l, (if i=k then (1:Int) else 0)=0 := by
        intro k hk; split <;> grind
      rw [List.map_congr_left a,zeroSum]; simp
    · have v : i ≠ j := by grind
      rw [if_neg v,ih nd.2 u]; simp

theorem dec_wt (p : Perm s) (ne : s.l ≠ []) : (dec p).wt true = p.wt false + 1 := by
  let m := s.l.min ne
  have hm : m ∈ s := List.min_mem ne
  have aux (i : Nat) (a : i ∈ s) : 1 - e (back s i) i = (if m=i then (1:Int) else 0) := by
    have := (back_ok a).2.2 m hm
    have : m ≤ i := List.min_le_of_mem a
    have : m ≤ back s i := List.min_le_of_mem (back_ok a).1
    unfold e at *; grind
  have h (i : Nat) (a : i ∈ s.l) :
      (dec p).cost true i = p.cost false i + ((fun j => if m=j then (1:Int) else 0) ∘ p.f) i := by
    rw [dec_cost _ a,aux _ (p.mem a)]; rfl
  unfold Perm.wt
  rw [List.map_congr_left h, sumPlus,← List.map_map, sumPerm (p.perm.map _), sumPoint _ s.nd hm]

theorem Links.wt {r : Spin s t} {p : Perm s} {q : Perm t} (a : Links r p q) (b : Bool) :
    q.wt b = p.wt b := by
  have h (i : Nat) (u : i ∈ s.l) : (q.cost b ∘ r.f) i + (r.pot ∘ p.f) i =
      p.cost b i + r.pot i := by
    simp only [Function.comp_apply,a.cost _ u]; omega
  have v := congrArg List.sum (List.map_congr_left h)
  rw [sumPlus,sumPlus,← List.map_map,← List.map_map,sumPerm (r.perm.map _),sumPerm (p.perm.map _)] at v
  unfold Perm.wt; omega
end
end Orbit
