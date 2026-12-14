import Geometry
set_option autoImplicit false
namespace Grid

def Strip (m : Nat) : Cells := fun x y => x ≤ m ∧ y ≤ 1
def Hit (P : Cells) (x : Nat) := ∃ y, y ≤ 1 ∧ P x y
def Both (P : Cells) (x : Nat) := P x 0 ∧ P x 1
def Spark (P : Cells) := ∃ i j, Near i j ∧ P i 0 ∧ P j 1
def Support (m : Nat) (S : Cells) :=
  Hit S 0 ∧ Hit S m ∧ ∀ x, x < m → Hit S x ∨ Hit S (x+1)

theorem spark_full {P : Cells} (h : Closed P) {i j : Nat}
    (d : Near i j) (a : P i 0) (b : P j 1) : Both P i ∧ Both P j := by
  by_cases e : i = j
  · subst j; exact ⟨⟨a,b⟩,a,b⟩
  have t : Adj i j := by unfold Adj; unfold Near at d; omega
  exact ⟨⟨a,h.turn t (.inr rfl) b a⟩,h.turn t.symm (.inl rfl) a b,b⟩

theorem advance {P : Cells} (h : Closed P) {i j : Nat}
    (d : Adj i j) (a : Both P i) (b : Hit P j) : Both P j := by
  obtain ⟨y,w,b⟩ := b
  rcases (show y=0 ∨ y=1 by omega) with rfl|rfl
  · exact (spark_full h (i:=j) (j:=i) (by unfold Adj at d; unfold Near; omega) b a.2).1
  · exact (spark_full h (i:=i) (j:=j) (by unfold Adj at d; unfold Near; omega) a.1 b).2

theorem one_gap {P : Cells} (h : Closed P) {i j u : Nat}
    (d : (i+1=j ∧ j+1=u) ∨ (u+1=j ∧ j+1=i))
    (a : Both P i) (b : Hit P u) : Hit P j := by
  obtain ⟨y,w,b⟩ := b
  have p : P i y := by
    rcases (show y=0 ∨ y=1 by omega) with rfl|rfl
    · exact a.1
    · exact a.2
  refine ⟨y,w,?_⟩
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.hor p b
  · exact h.hor b p

theorem ladder {m : Nat} {S : Cells} (bd : Sub S (Strip m))
    (a : Support m S) (b : Spark S) : Spans S (Strip m) := by
  intro P h s x y xy
  have hit {j} (v : Hit S j) : Hit P j := by
    obtain ⟨z,w,p⟩ := v
    exact ⟨z,w,s p⟩
  obtain ⟨i,j,d,p,q⟩ := b
  have f := (spark_full h d (s p) (s q)).1
  have t : Inside 0 m i := ⟨Nat.zero_le _,(bd p).1⟩
  have all : ∀ z, Inside 0 m z → Both P z := by
    refine walk (F:=Both P) t f ?_
    intro z w _ hw u e
    apply advance h u e
    by_cases g : Hit S w
    · exact hit g
    unfold Inside at hw
    rcases u with rfl|rfl
    · by_cases eq : z+1=m
      · exact hit (eq.symm ▸ a.2.1)
      exact one_gap h (.inl ⟨rfl,rfl⟩) e (hit ((a.2.2 (z+1) (by omega)).resolve_left g))
    · by_cases eq : w=0
      · exact hit (eq.symm ▸ a.1)
      have v : Hit S (w-1) := by
        have l := a.2.2 (w-1) (by omega)
        rw [show w-1+1=w by omega] at l
        exact l.resolve_right g
      exact one_gap h (.inr ⟨by omega,rfl⟩) e (hit v)
  have f' := all x ⟨Nat.zero_le _,xy.1⟩
  have w := xy.2
  rcases (show y=0 ∨ y=1 by omega) with rfl|rfl
  · exact f'.1
  · exact f'.2

/-- One simultaneous horizontal interpolation. -/
def Env (S : Cells) : Cells := fun x y =>
  S x y ∨ ∃ u, x = u+1 ∧ S u y ∧ S (u+2) y

theorem touch {S : Cells} {x y w : Nat} (d : Near x w) (a : Env S x y) :
    ∃ z, Near z w ∧ S z y := by
  rcases a with a|⟨u,rfl,p,q⟩
  · exact ⟨x,d,a⟩
  unfold Near at d
  by_cases e : w ≤ u+1
  · exact ⟨u,by unfold Near; omega,p⟩
  · exact ⟨u+2,by unfold Near; omega,q⟩

theorem no_start {m : Nat} {S : Cells} (bd : Sub S (Strip m)) (g : ¬ Spark S) :
    Closed (Env S) := by
  have small {i j} (a : Env S i j) : j ≤ 1 :=
    a.elim (fun p => (bd p).2) (fun ⟨_,_,p,_⟩ => (bd p).2)
  have ban {i j} (d : Near i j) (p : Env S i 0) (q : Env S j 1) : False := by
    obtain ⟨x,hx,r⟩ := touch d p
    obtain ⟨y,hy,t⟩ := touch (x:=j) (w:=x) ⟨hx.2,hx.1⟩ q
    exact g ⟨x,y,⟨hy.2,hy.1⟩,r,t⟩
  constructor
  · intro i j p q
    rcases p with p|⟨u,rfl,_,a⟩
    · rcases q with q|⟨u,e,a,_⟩
      · exact .inr ⟨i,rfl,p,q⟩
      · exact .inl (by rwa [show i+1=u by omega])
    · exact .inl a
  · intro i j p q; have := small q; omega
  · intro i j p q; have := small q; omega
  · intro i j p q; have := small p; omega
  · intro i j a b u v p q
    have r := small p
    have t := small q
    unfold Adj at u v
    rcases (show (j=0 ∧ b=1) ∨ (b=0 ∧ j=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ban (i:=a) (j:=i) (by unfold Near; omega) p q).elim
    · exact (ban (i:=i) (j:=a) (by unfold Near; omega) q p).elim

theorem must_hit {m : Nat} {S : Cells} (bd : Sub S (Strip m))
    (win : Spans S (Strip m)) {Q : Nat → Prop}
    (stable : ∀ i, Q i → Q (i+2) → Q (i+1)) (h : ∀ i, Hit S i → Q i) :
    ∀ x, x ≤ m → Q x := by
  let P : Cells := fun i _ => Q i
  have c : Closed P :=
    ⟨fun p q => stable _ p q, fun p _ => p, fun p q => stable _ p q,
     fun p q => stable _ p q,fun _ _ _ q => q⟩
  have s : Sub S P := fun i j p => h i ⟨j,(bd p).2,p⟩
  exact fun x hx => win P c s (x:=x) (y:=0) ⟨hx,by decide⟩

theorem strip_iff {m : Nat} {S : Cells} (bd : Sub S (Strip m)) :
    Spans S (Strip m) ↔ Support m S ∧ Spark S := by
  refine ⟨fun w => ?_,fun ⟨u,v⟩ => ladder bd u v⟩
  constructor
  · refine ⟨?_,?_,?_⟩
    · by_cases d : Hit S 0
      · exact d
      have t := must_hit bd w (Q:=fun i => 0<i) (by intros; omega)
        (fun i a => Nat.pos_of_ne_zero (fun e => d (e ▸ a))) 0 (Nat.zero_le _)
      omega
    · by_cases d : Hit S m
      · exact d
      have t := must_hit bd w (Q:=fun i => i<m) (by intros; omega)
        (by
          intro i a
          have e : i ≠ m := fun e => d (e ▸ a)
          obtain ⟨_,_,p⟩ := a
          have := (bd p).1
          omega) m (Nat.le_refl _)
      omega
    · intro x hx
      by_cases d : Hit S x ∨ Hit S (x+1)
      · exact d
      have t := must_hit bd w (Q:=fun i => i<x ∨ x+1<i) (by intros; omega)
        (by
          intro i a
          have h : i ≠ x := fun e => d (.inl (e ▸ a))
          have j : i ≠ x+1 := fun e => d (.inr (e ▸ a))
          omega) x (by omega)
      omega
  · by_cases g : Spark S
    · exact g
    have e := w _ (no_start bd g) (fun _ _ a => .inl a)
    have f (i) (hi : i ≤ 1) : S 0 i := by
      rcases e (x:=0) (y:=i) ⟨Nat.zero_le _,hi⟩ with a|⟨u,b,_⟩
      · exact a
      · omega
    exact ⟨0,0,by unfold Near; omega,f 0 (by decide),f 1 (by decide)⟩
#print axioms strip_iff
end Grid

