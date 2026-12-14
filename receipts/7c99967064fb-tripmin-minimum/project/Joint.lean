import Catalogue
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
namespace Trip.Low
def fibCase (f : Rule) := decide (f.1 = .p12 ∨ f.2 = .p13 ∨ f = (.p123,.e))
def both (f : Rule) (n : Nat) :=
  ∃ x, Reach f n x ∧ alive (ones x) = true ∧ peak x = M f n
def gt3 (y x : V) := decide (x.1 < y.1 ∧ x.2.1 < y.2.1 ∧ x.2.2 < y.2.2)
def splitAt (f : Rule) (n : Nat) := (allRows f n).all fun x =>
  !alive (ones x) || (allRows f n).any (fun y => gt3 y x)
def miss (f : Rule) (n : Nat) := (allRows f n).all fun x =>
  !alive (ones x) || decide (peak x < M f n)
def splitLevel (f : Rule) : Nat :=
  if f = (.p13,.p23) ∨ f = (.p23,.p12) then 8 else
  if f = (.p13,.e) ∨ f = (.p123,.p12) then 7 else 6
theorem finiteSplit (f : Rule) (h : fibCase f = false) :
    splitAt f (splitLevel f) = true ∧
    (6 < splitLevel f → miss f 6 = true) ∧ (7 < splitLevel f → miss f 7 = true) := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> first | contradiction | decide +kernel
theorem strong (f : Rule) (b : Bool) (x y : V) (h : gt3 y x = true) :
    gt3 (step f b y) (step f b x) = true := by
  simp only [gt3,decide_eq_true_eq] at *
  cases b
  · cases e : f.1 <;> simp [step,go,e,perm] <;> omega
  · cases e : f.2 <;> simp [step,go,e,perm] <;> omega
theorem retain (f : Rule) (n : Nat) (x : V) (r : Reach f n x) :
    pos x := by
  induction r with
  | zero => unfold pos root; decide
  | next b r ih => exact (oneStep _ _ _ ih).1
theorem splitting (f : Rule) (h : fibCase f = false) (n : Nat) (hn : splitLevel f ≤ n)
    (x : V) (r : Reach f n x) (a : alive (ones x) = true) :
    ∃ y, Reach f n y ∧ gt3 y x = true := by
  induction r with
  | zero => unfold splitLevel at hn; split at hn <;> (try split at hn) <;> omega
  | @next k v b r ih =>
    by_cases c : splitLevel f = k+1
    · have e := (finiteSplit f h).1
      rw [c] at e
      have l := List.all_eq_true.mp e _ (allRows_spec.mpr (Reach.next b r))
      simp only [a,Bool.not_true,Bool.false_or,List.any_eq_true] at l
      obtain ⟨y,hy,g⟩ := l
      exact ⟨y,allRows_spec.mp hy,g⟩
    · have g : alive (ones v) = true := by
        rw [(oneStep f b v (retain _ _ _ r)).2] at a
        have aux (u : Mask) (e : alive (δ f b u) = true) : alive u = true := by
          rcases u with ⟨i,j,k⟩
          cases i <;> cases j <;> cases k <;> try rfl
          cases b
          · cases t : f.1 <;> simp [δ,go,t,perm,alive] at e
          · cases t : f.2 <;> simp [δ,go,t,perm,alive] at e
        exact aux _ a
      obtain ⟨y,hy,gg⟩ := ih (by omega) g
      exact ⟨_,.next b hy,strong _ _ _ _ gg⟩
theorem excludes (f : Rule) (h : fibCase f = false) (n : Nat) (hn : 6 ≤ n) : ¬ both f n := by
  rintro ⟨x,hx,a,e⟩
  by_cases c : splitLevel f ≤ n
  · obtain ⟨y,hy,g⟩ := splitting f h n c x hx a
    have le := (max_iff _ _).mp (Nat.le_refl (M f n)) y (allRows_spec.mpr hy)
    simp [gt3] at g
    simp only [peak] at le e
    omega
  · have l : splitLevel f ≤ 8 := by unfold splitLevel; split <;> (try split) <;> decide
    have u : miss f n = true := by
      rcases (show n = 6 ∨ n = 7 by omega) with rfl|rfl
      · exact (finiteSplit f h).2.1 (by omega)
      · exact (finiteSplit f h).2.2 (by omega)
    have z := List.all_eq_true.mp u _ (allRows_spec.mpr hx)
    simp [a,e] at z
#print axioms excludes
def fib : Nat → Nat
 | 0 => 1
 | 1 => 2
 | k+2 => fib (k+1) + fib k
theorem fmono (i : Nat) : fib i ≤ fib (i+1) := by
  cases i with
  | zero => decide
  | succ i => rw [fib]; omega
def FB (i : Nat) (x : V) :=
  x.1 ≤ fib i ∧ x.2.1 ≤ fib i ∧ x.2.2 ≤ fib i ∧
  x.1+x.2.1 ≤ fib (i+1) ∧ x.1+x.2.2 ≤ fib (i+1) ∧ x.2.1+x.2.2 ≤ fib (i+1)
theorem fb {F : Rule} {i : Nat} {x : V} (h : Reach F i x) : FB i x := by
  induction h with
  | zero => unfold FB; decide
  | @next n x b _ ih =>
    have e : fib (n+1+1) = fib (n+1) + fib n := fib.eq_3 n
    have le := fmono n
    unfold FB at *
    cases b
    · cases p : F.1 <;> simp [step,go,perm,p] <;> omega
    · cases p : F.2 <;> simp [step,go,perm,p] <;> omega
theorem attain (f : Rule) (h : fibCase f = true) (k : Nat) :
    Reach f (k+1) (fib k,1,fib (k+1)) ∨ Reach f (k+1) (fib (k+1),1,fib k) := by
  simp [fibCase] at h
  rcases h with l|r|rfl
  · left
    induction k with
    | zero => simpa [root,step,go,l,perm,fib] using Reach.next false (Reach.zero (F:=f))
    | succ k ih =>
      simpa only [step,go,l,perm,Bool.false_eq_true,↓reduceIte,Nat.add_eq,fib.eq_3,
        Nat.add_comm (fib k) (fib (k+1))] using Reach.next false ih
  · right
    induction k with
    | zero => simpa [root,step,go,r,perm,fib] using Reach.next true (Reach.zero (F:=f))
    | succ k ih => simpa [step,go,r,perm,fib.eq_3] using Reach.next true ih
  · induction k with
    | zero => exact Or.inr (.next false .zero)
    | succ k ih =>
      rcases ih with g|g
      · right
        have u := Reach.next false g
        simp [step,go,perm] at u
        rw [fib.eq_3, Nat.add_comm (fib (k+1)) (fib k)]
        exact u
      · left; simpa [step,go,perm,fib.eq_3] using Reach.next true g
theorem together (f : Rule) (h : fibCase f = true) (n : Nat) :
    both f n ∧ M f n = fib n := by
  have att : ∃ v, Reach f n v ∧ alive (ones v) = true ∧ peak v = fib n := by
    cases n with
    | zero => exact ⟨_,.zero,rfl,rfl⟩
    | succ i =>
      have le := fmono i
      have hp : 1 ≤ fib (i+1) := by
        induction i with
        | zero => decide
        | succ k ih => rw [fib.eq_3]; omega
      rcases attain f h i with g|g <;> refine ⟨_,g,by simp [ones,each,alive],?_⟩ <;>
        simp only [peak] <;> omega
  obtain ⟨v,hv,a,e⟩ := att
  have E : M f n = fib n := M_eq ⟨⟨v,hv,e⟩,fun x hx => by
    have b := fb hx; unfold FB at b; unfold peak; omega⟩
  exact ⟨⟨v,hv,a,e.trans E.symm⟩,E⟩
def jointAt (t : Triple) (n : Nat) :=
  ∃ w, List.length w = n ∧ alive (ones (vertex t w)) = true ∧
    ∀ z, List.length z = n → peak (vertex t z) ≤ peak (vertex t w)
theorem project (t : Triple) (w : List Bool) :
    alive (ones (vertex t w)) = alive (ones (walk (step (norm t)) w.reverse)) ∧
    peak (vertex t w) = peak (walk (step (norm t)) w.reverse) := by
  rw [← normal]
  exact ⟨by
    have e (p : Perm) (x : V) : alive (ones x) = alive (ones (turn p x)) := by
      cases p <;> simp [ones,each,alive,turn,perm,Bool.or_comm,Bool.or_left_comm]
    exact e _ _,(peak_turn _ _).symm⟩
theorem projectBoth (t : Triple) (n : Nat) : jointAt t n ↔ both (norm t) n := by
  constructor
  · rintro ⟨w,hw,a,b⟩
    have reach := reach_walk (norm t) w.reverse
    rw [List.length_reverse,hw] at reach
    refine ⟨_,reach,(project t w).1.symm.trans a,Nat.le_antisymm ?_ ?_⟩
    · exact (max_iff _ _).mp (Nat.le_refl (M (norm t) n)) _ (allRows_spec.mpr reach)
    · apply (M_le _ _ _).mpr
      intro z hz
      have g := b z.reverse (by simpa)
      rw [(project t z.reverse).2,List.reverse_reverse,(project t w).2] at g
      exact g
  · rintro ⟨v,hv,a,e⟩
    obtain ⟨w,hw,rfl⟩ := walk_reach hv
    refine ⟨w.reverse,by simp [hw],?_,?_⟩
    · rw [(project t _).1,List.reverse_reverse,a]
    · intro z hz
      rw [(project t z).2,(project t _).2,List.reverse_reverse,e]
      exact (M_le _ _ _).mp (Nat.le_refl (M (norm t) n)) _ (by simp [hz])
theorem dichotomy (t : Triple) (n : Nat) (hn : 6 ≤ n) :
    jointAt t n ↔ fibCase (norm t) = true := by
  rw [projectBoth]
  cases h : fibCase (norm t) with
  | true => exact iff_of_true (together _ h n).1 rfl
  | false => exact iff_of_false (excludes _ h _ hn) (by decide)
theorem numberJoint : (triples.filter fun t => fibCase (norm t)).length = 72 := by decide +kernel
theorem boundary : both (.p13,.p23) 5 ∧ fibCase (.p13,.p23) = false := by
  have e : (allRows (.p13,.p23) 5).any (fun x =>
    alive (ones x) && decide (peak x = M (.p13,.p23) 5)) = true := by decide +kernel
  obtain ⟨v,hv,he⟩ := List.any_eq_true.mp e
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨⟨v,allRows_spec.mp hv,he⟩,rfl⟩
#print axioms dichotomy
#print axioms boundary
end Trip.Low

