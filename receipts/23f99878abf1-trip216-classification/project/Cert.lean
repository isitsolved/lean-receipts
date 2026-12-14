import Cone
set_option autoImplicit false
namespace Trip.A486
abbrev Item := Start × Word
def weight (x : Item) := age x.1 + x.2.length
def hit (x : Item) (u : Frame) := run x.2 (u x.1)
def test (p q : Item) : Bool :=
  let a := if p.1 = q.1 then 1 else hi p.1
  let b := if p.1 = q.1 then 1 else lo q.1
  let ok := fun v => leq (sm a (run p.2 v)) (sm b (run q.2 v))
  ok r00 && ok r01 && ok r10 && ok r11
theorem test_ok {p q : Item} {u : Frame} (h : Valid u) (e : test p q = true) :
    below (hit p u) (hit q u) := by
  simp only [test,Bool.and_eq_true,leq_spec] at e
  unfold hit
  by_cases a : p.1=q.1
  · simp only [a,if_true] at e
    rw [a]
    apply sm_cancel (a := 1) (by decide)
    apply corners (h.1 _)
    rintro v (rfl|rfl|rfl|rfl)
    · exact e.1.1.1
    · exact e.1.1.2
    · exact e.1.2
    · exact e.2
  · simp only [if_neg a] at e
    apply sm_cancel (a := hi p.1) (by cases p.1 <;> decide)
    apply trans _ (show below (sm (lo q.1) (run q.2 (u p.1))) _ from by
      rw [← run_mul,← run_mul]; exact run_le _ (h.2 _ _))
    apply corners (h.1 _)
    rintro v (rfl|rfl|rfl|rfl)
    · exact e.1.1.1
    · exact e.1.1.2
    · exact e.1.2
    · exact e.2

def score (n : Nat) (u : Frame) (w : Item) := best f (n-weight w) (hit w u)
def joint (n : Nat) (u : Frame) := max (best f n (u .z))
  (max (best f (n-3) (u .a)) (best f (n-7) (u .b)))
def nxt (n : Nat) (u : Frame) := max (joint (n-10) (shift .z u))
  (max (joint (n-14) (shift .a u)) (joint (n-18) (shift .b u)))
theorem member (i : Start) (n : Nat) (u : Frame) :
    best f (n-age i) (u i) ≤ joint n u := by
  cases i <;> simp only [age,joint,Nat.sub_zero] <;> omega
theorem option_le (i : Start) (n : Nat) (u : Frame) :
    joint (n-(P i).length) (shift i u) ≤ nxt n u := by
  have e : (P i).length = (match i with | .z => 10 | .a => 14 | .b => 18) := by cases i <;> decide
  rw [e]
  cases i <;> unfold nxt <;> simp only <;> omega
theorem prefix_le (w : Word) (v : V) (n : Nat) :
    best f n (run w v) ≤ best f (n+w.length) v := by
  induction w generalizing n with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [List.length_cons,show n+(w.length+1)=n+1+w.length by omega]
    apply Nat.le_trans _ (ih _)
    cases b <;> simp only [best,run,F] <;> omega
theorem subword (w : Word) (v : V) (n : Nat) (hn : w.length ≤ n) :
    best f (n-w.length) (run w v) ≤ best f n v := by
  simpa only [Nat.sub_add_cancel hn] using prefix_le w v (n-w.length)
theorem nxt_le (n : Nat) (u : Frame) (hn : 25 ≤ n) : nxt n u ≤ joint n u := by
  have H (i j : Start) :
      best f (n-(P i).length-age j) (shift i u j) ≤ joint n u := by
    have e : (P i).length ≤ n-age j := by
      have l : (P i).length ≤ 18 := by cases i <;> decide
      have a : age j ≤ 7 := by cases j <;> decide
      omega
    rw [show n-(P i).length-age j=n-age j-(P i).length by omega]
    exact Nat.le_trans (subword _ _ _ e) (member j n u)
  have L (i : Start) : joint (n-(P i).length) (shift i u) ≤ joint n u :=
    Nat.max_le.mpr ⟨H i .z,Nat.max_le.mpr ⟨H i .a,H i .b⟩⟩
  exact Nat.max_le.mpr ⟨L .z,Nat.max_le.mpr ⟨L .a,L .b⟩⟩

def good (i j : Start) (w : Word) : Item := (i,w++P j)
theorem good_le (i j : Start) (w : Word) (n : Nat) (u : Frame)
    (h : weight (good i j w) ≤ n) : score n u (good i j w) ≤ nxt n u := by
  unfold score hit
  simp only [weight,good,List.length_append,run_cat] at h ⊢
  rw [show n-(age i+(w.length+(P j).length)) = n-(P j).length-age i-w.length by omega]
  exact Nat.le_trans (subword _ _ _ (by omega)) (Nat.le_trans (member i _ (shift j u)) (option_le j n u))

inductive To where
  | ref (index : Nat)
  | endAt (i j : Start) (w : Word)
def childAt (p : Item) (b : Bool) : Item := (p.1,b::p.2)
def cmp (p q : Item) := weight p == weight q && test p q
def witness (L : List Item) (p : Item) : To → Bool
 | .ref i => match L[i]? with | none => false | some q => cmp p q
 | .endAt i j w => cmp p (good i j w)
def verify (L : List Item) : List Item → List (To × To) → Bool
 | [],_ => true
 | _::_,[] => false
 | p::ps,(a,b)::ws => (weight p).ble 60 && witness L (childAt p false) a &&
    witness L (childAt p true) b && verify L ps ws
def Covers (n : Nat) (u : Frame) (L : List Item) := ∀ p ∈ L, score n u p ≤ nxt n u
theorem check {u : Frame} {n : Nat} {L S : List Item} {W : List (To × To)}
    (hu : Valid u) (hn : 61 ≤ n) (hl : Covers n u L) (ok : verify L S W = true) :
    Covers n u S := by
  have go (p : Item) (a : To) (hp : weight p ≤ n) (ha : witness L p a = true) :
      score n u p ≤ nxt n u := by
    have aux (q : Item) (h : cmp p q = true) (b : weight q ≤ n → score n u q ≤ nxt n u) :
        score n u p ≤ nxt n u := by
      simp only [cmp,Bool.and_eq_true,beq_iff_eq] at h
      apply Nat.le_trans _ (b (h.1 ▸ hp))
      unfold score
      rw [h.1]
      exact best_mono _ _ (test_ok hu h.2)
    cases a with
    | ref i =>
      cases h : L[i]? with
      | none => simp [witness,h] at ha
      | some q =>
        simp only [witness,h] at ha
        exact aux q ha (fun _ => hl _ (List.mem_of_getElem? h))
    | endAt i j w => exact aux _ ha (good_le i j w n u)
  induction S generalizing W with
  | nil => simp [Covers]
  | cons p ps ih =>
    cases W with
    | nil => simp [verify] at ok
    | cons ab ws =>
      simp only [verify,Bool.and_eq_true,Nat.ble_eq] at ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · have hh := ok.1.1.1
        have add (b : Bool) : weight (childAt q b) = weight q + 1 := by
          simp [weight,childAt,Nat.add_assoc]
        have h0 := go _ _ (by rw [add]; omega) ok.1.1.2
        have h1 := go _ _ (by rw [add]; omega) ok.1.2
        unfold score at *
        rw [show n-weight q=n-(weight q+1)+1 by omega,best]
        rw [add] at h0 h1
        exact Nat.max_le.mpr ⟨h0,h1⟩
      · exact ih ok.2 q e
end Trip.A486
