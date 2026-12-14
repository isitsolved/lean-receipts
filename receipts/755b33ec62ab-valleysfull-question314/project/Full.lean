import Triangle
import Formula
set_option autoImplicit false
namespace MW
/-- Check each prefix, including the last, and the final totals.
    Coordinates x and y count the U and D steps already consumed. -/
def tracePath (a b n : Nat) : Nat → Nat → Word → Prop
 | x,y,[] => b*y ≤ a*x ∧ x=b*n ∧ y=a*n
 | x,y,true::w => b*y ≤ a*x ∧ tracePath a b n (x+1) y w
 | x,y,false::w => b*y ≤ a*x ∧ tracePath a b n x (y+1) w

def RationalWord (a b n : Nat) (w : Word) := w≠[] ∧ tracePath a b n 0 0 w

theorem prefix_bound {a b n x y w} (h : tracePath a b n x y w) : b*y≤a*x := by
  cases w with
  | nil => exact h.1
  | cons c w => cases c <;> exact h.1

theorem climb (a b n x y k w) :
    tracePath a b n x y (run true k w) ↔
      b*y≤a*x ∧ tracePath a b n (x+k) y w := by
  induction k generalizing x with
  | zero => exact ⟨fun h => ⟨prefix_bound h,h⟩,fun h => h.2⟩
  | succ k ih =>
    rw [run,tracePath,ih,show x+1+k=x+(k+1) by omega,Nat.mul_succ]
    grind

theorem descend (a b n x y k w) :
    tracePath a b n x y (run false k w) ↔ tracePath a b n x (y+k) w := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [run,tracePath,ih,show y+1+k=y+(k+1) by omega]
    exact ⟨fun h => h.2,fun h => ⟨Nat.le_trans
      (Nat.mul_le_mul_left b (by omega : y≤y+(k+1))) (prefix_bound h),h⟩⟩

theorem trace_peaks (a b n x y p) :
    tracePath a b n x y (word p) ↔ SafeAt a b x y p ∧ x+up p=b*n ∧ y+dn p=a*n := by
  induction p generalizing x y with
  | nil =>
    simp only [word,tracePath,up,dn,Nat.add_zero]
    constructor
    · rintro ⟨c,u,v⟩
      refine ⟨?_,u,v⟩
      rintro _ _ ⟨A,B,z,rfl,rfl⟩
      have g : A=[] := by symm at z; exact (List.append_eq_nil_iff.mp z).1
      subst A
      exact c
    · exact fun h => ⟨h.1 _ _ (origin _),h.2⟩
  | cons z p ih =>
    obtain ⟨u,v⟩ := z
    rw [word,climb,descend,ih,safe_cons,up,dn]
    simp only [and_assoc,Nat.add_assoc]

theorem board_word (a b n p) : RationalWord a b n (word p) ↔ Board a b n p := by
  simp only [RationalWord,Ne,word_empty,trace_peaks,Nat.zero_add,Board]
  grind

theorem decompose (a b n x y w) (ha : 0<a) (t : tracePath a b n x y w) :
    ∃ k p, w=run false k (word p) := by
  induction w generalizing x y with
  | nil => exact ⟨0,[],rfl⟩
  | cons c w ih =>
    cases c with
    | false =>
      obtain ⟨k,p,e⟩ := ih x (y+1) t.2
      exact ⟨k+1,p,by rw [e]; rfl⟩
    | true =>
      obtain ⟨k,p,e⟩ := ih (x+1) y t.2
      subst w
      cases k with
      | succ k => exact ⟨0,(0,k)::p,rfl⟩
      | zero =>
        cases p with
        | nil =>
          have e : a*(x+1)=b*y := by
            rw [show x+1=b*n from t.2.2.1,show y=a*n from t.2.2.2]
            ac_rfl
          rw [Nat.mul_succ] at e
          have := t.1
          omega
        | cons z p =>
          obtain ⟨u,v⟩ := z
          exact ⟨0,(u+1,v)::p,rfl⟩

theorem parse_rational {a b n w} (ha : 0<a) (hb : 0<b) (d : RationalWord a b n w) :
    ∃ p, Board a b n p ∧ word p=w := by
  obtain ⟨k,p,rfl⟩ := decompose _ _ _ _ _ _ ha d.2
  cases k with
  | zero => exact ⟨p,(board_word ..).mp d,rfl⟩
  | succ k =>
    have h := prefix_bound d.2.2
    simp at h
    omega

def WordF (a b n i j : Nat) (w : Word) :=
  RationalWord a b n w ∧ ∃ p, word p=w ∧ mu p=i ∧ (valleys 0 0 p).length=j

def WordH (a b n i j : Nat) (w : Word) :=
  RationalWord a b n w ∧ avoids w ∧ ∃ p, word p=w ∧ (valleys 0 0 p).length=i ∧
    eligible a b p=i-j

theorem cell_words (a b n i j) :
    Counts (Cell a b n i j) (fTriangle a b n i j) ∧
    Counts (WordF a b n i j) (fTriangle a b n i j) := by
  rw [f_eq]
  refine ⟨Rows.cell_count ..,?_⟩
  apply ((Rows.bots_count a b n i j).image word (fun _ _ _ _ => unique_word)).congr
  intro w
  constructor
  · rintro ⟨p,⟨d,rfl,rfl⟩,rfl⟩
    exact ⟨(board_word ..).mpr d,p,rfl,rfl,(coordinates p 0 0).1⟩
  · rintro ⟨d,p,rfl,rfl,e⟩
    exact ⟨p,⟨(board_word ..).mp d,rfl,(coordinates p 0 0).1.symm.trans e⟩,rfl⟩

theorem top_words (a b n i j) : Counts (WordH a b n i j) (oriented a b n i j) := by
  apply ((max_count a b n i j).image word (fun _ _ _ _ => unique_word)).congr
  intro w
  constructor
  · rintro ⟨p,⟨d,t,rfl,s⟩,rfl⟩
    exact ⟨(board_word ..).mpr d,(avoids_iff p).mpr t,p,rfl,(coordinates p 0 0).1,s⟩
  · rintro ⟨d,t,p,rfl,e,s⟩
    exact ⟨p,⟨(board_word ..).mp d,(avoids_iff p).mp t,(coordinates p 0 0).1.symm.trans e,s⟩,rfl⟩

/-- Mu and Welker, Question 3.14. Counts on genuine faces, equality
    with word statistics, and the signed h row as a natural cardinality. -/
theorem question314 (a b n i j : Nat) (ha : 0<a) (hb : 0<b) (l : j≤i) :
    (∀ w, RationalWord a b n w ↔ ∃ p, Board a b n p ∧ word p=w) ∧
    (∀ p, Board a b n p → Degree a b n (V p) (mu p) ∧
      (TopFace a b n (V p) ↔ avoids (word p))) ∧
    Counts (Cell a b n i j) (fTriangle a b n i j) ∧
    Counts (WordF a b n i j) (fTriangle a b n i j) ∧
    ∃ m : Nat, hTriangle a b n i j = (m:Int) ∧ Counts (WordH a b n i j) m := by
  refine ⟨fun w => ⟨parse_rational ha hb,?_⟩,fun _ d => ⟨degree_mu d,top_iff d⟩,
    (cell_words ..).1,(cell_words ..).2,_,h_eq _ _ _ _ _ l,top_words ..⟩
  rintro ⟨p,d,rfl⟩
  exact (board_word ..).mpr d
end MW

#print axioms MW.question314
#print axioms MW.profile_counts
#print axioms MW.closedF
#print axioms MW.closedH
#print axioms MW.row_only
#print axioms MW.degree_mu
#print axioms MW.top_iff
#print axioms MW.capacity
#print axioms MW.attain
#print axioms MW.board_word
#print axioms MW.parse_rational
#print axioms MW.cell_words
#print axioms MW.h_eq
#print axioms MW.max_count
#print axioms MW.corollary
#print axioms MW.profiled
