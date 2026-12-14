import Routes
set_option autoImplicit false
namespace Grid

theorem too_far (w : Bool) {m x r n} (e : x+2*n<m) :
    Counts (Run w m x r n) 0 :=
  zero (fun _ z => by have := z.1.maxend; omega)

theorem behind (w : Bool) {m x r n} (e : m<x) :
    Counts (Run w m x r n) 0 :=
  zero (fun _ z => by have := (z.1.props.1 z.1.front.1).1; omega)

/-- No short steps. A spark cannot occur. -/
theorem slack0 (n : Nat) (w : Bool) (x r m : Nat) (s : r ≤ 1) (e : m=x+2*n) :
    Counts (Run w m x r n) (if w then 0 else 2^n) := by
  induction n generalizing x r with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at e
    subst m
    cases w
    · apply (one (pt x r)).congr
      intro S
      constructor
      · rintro rfl; exact ⟨.last _ _ s,by simp⟩
      · rintro ⟨h,_⟩; cases h; rfl
    · apply zero
      rintro S ⟨p,h⟩
      cases p
      obtain ⟨i,j,_,a,b⟩ := h rfl
      unfold pt at a b
      omega
  | succ n ih =>
    have v := five (m:=m) (x:=x) (w:=w) (n:=n) s
      (too_far _ (by omega)) (too_far _ (by omega)) (too_far _ (by omega))
      (ih _ _ (by omega) (by omega)) (ih _ _ (by omega) (by omega))
    apply v.num
    cases w <;> simp [Nat.pow_succ] <;> omega

/-- One step of length one. Use doubled counts to stay in Nat. -/
theorem slack1 (n : Nat) (w : Bool) (x r m : Nat) (s : r ≤ 1) (e : m+1=x+2*n) :
    ∃ c, Counts (Run w m x r n) c ∧ 2*c = (if w then 1 else 2)*(n*2^n) := by
  induction n generalizing x r with
  | zero => exact ⟨0,behind _ (by omega),by simp⟩
  | succ n ih =>
    obtain ⟨a,u,hu⟩ := ih (x+2) 0 (by omega) (by omega)
    obtain ⟨b,v,hv⟩ := ih (x+2) 1 (by omega) (by omega)
    have z := five (m:=m) (x:=x) (w:=w) (n:=n) s
      (too_far _ (by omega)) (slack0 _ _ _ _ _ s (by omega))
      (slack0 _ _ _ _ _ (by omega) (by omega)) u v
    refine ⟨_,z,?_⟩
    cases w <;> simp only [Bool.false_eq_true,if_false,if_true,ite_self,Nat.pow_succ,
      Nat.add_mul,Nat.one_mul,Nat.mul_two,Nat.mul_add] at * <;> omega

theorem step_arith (k d e a b c f : Nat)
    (ih : 2*(d+e)=(k+1)*(3*k+2)*2^k)
    (ha : 2*a=(k+1)*2^(k+1)) (hb : 2*b=2*((k+1)*2^(k+1)))
    (hc : 2*c=(k+1)*2^(k+1)) (hf : 2*f=2*((k+1)*2^(k+1))) :
    2*((2^(k+1)+(a+b)+(d+e))+(0+(c+f)+(d+e))) =
      (k+1+1)*(3*(k+1)+2)*2^(k+1) := by
  rw [Nat.pow_succ] at *
  grind

/-- Slack two, allowing the two starting rows. -/
theorem slack2 (k : Nat) (x m : Nat) (e : m=x+2*k) :
    ∃ d f, Counts (Run true m x 0 (k+1)) d ∧ Counts (Run true m x 1 (k+1)) f ∧
      2*(d+f)=(k+1)*(3*k+2)*2^k := by
  induction k generalizing x with
  | zero =>
    have z (r) (s : r ≤ 1) := five (m:=m) (x:=x) (w:=true) (n:=0) s
      (slack0 _ _ _ _ _ (by omega) (by omega)) (behind _ (by omega))
      (behind _ (by omega)) (behind _ (by omega)) (behind _ (by omega))
    exact ⟨_,_,z 0 (by decide),z 1 (by decide),by decide⟩
  | succ k ih =>
    obtain ⟨d,f,j,l,v⟩ := ih (x+2) (by omega)
    have q := slack0 (k+1) false x 1 m (by omega) (by omega)
    obtain ⟨a,A,ha⟩ := slack1 (k+1) true (x+1) 0 m (by decide) (by omega)
    obtain ⟨b,B,hb⟩ := slack1 (k+1) false (x+1) 1 m (by decide) (by omega)
    obtain ⟨c,C,hc⟩ := slack1 (k+1) true (x+1) 1 m (by decide) (by omega)
    obtain ⟨g,G,hg⟩ := slack1 (k+1) false (x+1) 0 m (by decide) (by omega)
    simp only [Bool.false_eq_true,if_false,if_true,Nat.one_mul] at ha hb hc hg
    exact ⟨_,_,five (r:=0) (by decide) q A B j l,five (r:=1) (by decide) q C G j l,
      step_arith k d f a b c g v ha hb hc hg⟩

/-- Actual optimal seed sets on the board of width 2*k+1 and height two. -/
theorem strip_exact (k : Nat) (hk : k ≥ 1) :
    Counts (Optimal (board (2*k) 1)) ((k+1)*(3*k+2)*2^(k-1)) := by
  obtain ⟨d,f,g,h,q⟩ := slack2 k 0 (2*k) (by omega)
  have s := g.plus h (by
    intro S a b
    have := disrow a.1.front b.1.front
    omega)
  apply (s.congr (fun S => (run_optimal k S).symm)).num
  have e : 2^k=2^(k-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hk,Nat.pow_succ]
  rw [e,← Nat.mul_assoc] at q
  omega
#print axioms strip_exact
end Grid

