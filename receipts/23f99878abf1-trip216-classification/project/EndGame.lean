import Cert
set_option autoImplicit false
namespace Trip.A486
def flat (v : V) : V := (v.1,v.1,v.1)
def upper (v w : V) := below v (flat w)
theorem upper_add {v w x y : V} (h : upper v w) (j : upper x y) :
    upper (plus v x) (plus w y) := plus_le h j
theorem upper_sm (a : Nat) {v w : V} (h : upper v w) : upper (sm a v) (sm a w) := sm_le a h
theorem upper_cancel {a : Nat} {v w : V} (e : 0 < a) (h : upper (sm a v) (sm a w)) :
    upper v w := sm_cancel e h
theorem upper_trans {v w x : V} (h : upper v w) (j : below w x) : upper v x :=
  trans h (show below (flat w) (flat x) from ⟨j.1,j.1,j.1⟩)
theorem ucorners {p q : Word} {a b : Nat} {v : V}
    (h : Box v) (e : ∀ u, u = r00 ∨ u = r01 ∨ u = r10 ∨ u = r11 →
      upper (sm a (run p u)) (sm b (run q u))) :
    upper (sm a (run p v)) (sm b (run q v)) := by
  obtain ⟨i,j,k,l,eq⟩ := span h
  have aux (w : Word) (t : Nat) :
      sm 20000 (sm t (run w v)) = plus
        (plus (sm i (sm t (run w r00))) (sm j (sm t (run w r01))))
        (plus (sm k (sm t (run w r10))) (sm l (sm t (run w r11)))) := by
    have hh := congrArg (fun x => sm t (run w x)) eq
    simp only [run_mul,run_add] at hh
    simp only [sm,plus,Prod.mk.injEq] at hh ⊢
    grind
  apply upper_cancel (a := 20000) (by decide)
  rw [aux,aux]
  exact upper_add (upper_add (upper_sm i (e _ (.inl rfl))) (upper_sm j (e _ (.inr (.inl rfl)))))
    (upper_add (upper_sm k (e _ (.inr (.inr (.inl rfl))))) (upper_sm l (e _ (.inr (.inr (.inr rfl))))))
def utest (p q : Item) : Bool :=
  let a := if p.1 = q.1 then 1 else hi p.1
  let b := if p.1 = q.1 then 1 else lo q.1
  let ok := fun v => leq (sm a (run p.2 v)) (flat (sm b (run q.2 v)))
  ok r00 && ok r01 && ok r10 && ok r11
theorem utest_ok {p q : Item} {u : Frame} (h : Valid u) (e : utest p q = true) :
    upper (hit p u) (hit q u) := by
  simp only [utest,Bool.and_eq_true,leq_spec] at e
  unfold hit
  by_cases a : p.1=q.1
  · simp only [a,if_true] at e
    rw [a]
    apply upper_cancel (a := 1) (by decide)
    apply ucorners (h.1 _)
    rintro v (rfl|rfl|rfl|rfl)
    · exact e.1.1.1
    · exact e.1.1.2
    · exact e.1.2
    · exact e.2
  · simp only [if_neg a] at e
    apply upper_cancel (a := hi p.1) (by cases p.1 <;> decide)
    apply upper_trans _ (show below (sm (lo q.1) (run q.2 (u p.1))) _ from by
      rw [← run_mul,← run_mul]; exact run_le _ (h.2 _ _))
    apply ucorners (h.1 _)
    rintro v (rfl|rfl|rfl|rfl)
    · exact e.1.1.1
    · exact e.1.1.2
    · exact e.1.2
    · exact e.2


def Xs : Start → Word | .z => [] | .a => X | .b => X++X
def ending : Start → Word | .z => [] | .a => [true,false,false] | .b => [true,false,false]++X
def tail (j e : Start) := [false,false]++ending e++[true,false]++Xs j
abbrev Code := Start × List Start × Start × Start
def route : List Start → Word → Word
 | [],w => w
 | i::is,w => route is w ++ P i
def terminal (c : Code) : Item := (c.1,route c.2.1 (tail c.2.2.1 c.2.2.2))
def Safe (n : Nat) (u : Frame) (m : Nat) :=
  ∀ c : Code, weight (terminal c) = n → (hit (terminal c) u).1 ≤ m
def At (n : Nat) (u : Frame) (m : Nat) (L : List Item) := ∀ p ∈ L, score n u p ≤ m
def finalCheck (n : Nat) : List Item → List Code → Bool
 | [],_ => true
 | _::_,[] => false
 | p::ps,c::cs => (weight p == n) && (weight (terminal c) == n) &&
     utest p (terminal c) && finalCheck n ps cs
theorem finalOK {u : Frame} {n m : Nat} {L : List Item} {cs : List Code}
    (hu : Valid u) (hs : Safe n u m) (ok : finalCheck n L cs = true) : At n u m L := by
  induction L generalizing cs with
  | nil => simp [At]
  | cons p ps ih =>
    cases cs with
    | nil => simp [finalCheck] at ok
    | cons c cs =>
      simp only [finalCheck,Bool.and_eq_true,beq_iff_eq] at ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · have h := utest_ok hu ok.1.2
        have h' := hs c ok.1.1.2
        simp only [upper,below,flat] at h
        rw [score,ok.1.1.1,Nat.sub_self,best,peak]
        omega
      · exact ih ok.2 q e
def refCheck (L : List Item) (p : Item) (i : Nat) :=
  match L[i]? with | none => false | some q => cmp p q
def links (k : Nat) (L : List Item) : List Item → List (Nat × Nat) → Bool
 | [],_ => true
 | _::_,[] => false
 | p::ps,(a,b)::ws => weight p == k && refCheck L (childAt p false) a &&
    refCheck L (childAt p true) b && links k L ps ws
theorem linksOK {u : Frame} {n m k : Nat} {L S : List Item} {W : List (Nat × Nat)}
    (hu : Valid u) (hn : k < n) (hl : At n u m L) (ok : links k L S W = true) :
    At n u m S := by
  have go (p : Item) (a : Nat) (ha : refCheck L p a = true) : score n u p ≤ m := by
    cases h : L[a]? with
    | none => simp [refCheck,h] at ha
    | some q =>
      simp only [refCheck,h,cmp,Bool.and_eq_true,beq_iff_eq] at ha
      apply Nat.le_trans _ (hl _ (List.mem_of_getElem? h))
      unfold score
      rw [ha.1]
      exact best_mono _ _ (test_ok hu ha.2)
  induction S generalizing W with
  | nil => simp [At]
  | cons p ps ih =>
    cases W with
    | nil => simp [links] at ok
    | cons ab ws =>
      simp only [links,Bool.and_eq_true,beq_iff_eq] at ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · have hh := ok.1.1.1
        have add (b : Bool) : weight (childAt q b) = weight q + 1 := by
          simp [weight,childAt,Nat.add_assoc]
        have h0 := go _ _ ok.1.1.2
        have h1 := go _ _ ok.1.2
        unfold score at *
        rw [show n-weight q=n-(weight q+1)+1 by omega,best]
        rw [add] at h0 h1
        exact Nat.max_le.mpr ⟨h0,h1⟩
      · exact ih ok.2 q e
end Trip.A486
