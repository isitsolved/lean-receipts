import Transform
set_option autoImplicit false
namespace MW
abbrev Word := List Bool

def run (b : Bool) : Nat → Word → Word
 | 0,w => w
 | k+1,w => b::run b k w

def word : Path → Word
 | [] => []
 | (a,b)::p => run true (a+1) (run false (b+1) (word p))

def legal : Nat → Word → Prop
 | h,[] => h=0
 | h,true::w => legal (h+1) w
 | h,false::w => 0<h ∧ legal (h-1) w

def DyckWord (n : Nat) (w : Word) := w≠[] ∧ wt w=n ∧ legal 0 w

theorem down (n h : Nat) (w : Word) : legal h (run false n w) ↔
    n≤h ∧ legal (h-n) w := by
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih =>
    rw [run,legal,ih,show h-1-n=h-(n+1) by omega]
    grind

theorem rise (n h : Nat) (w : Word) :
    legal h (run true n w) ↔ legal (h+n) w := by
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih => rw [run,legal,ih,show h+1+n=h+(n+1) by omega]

theorem reads (h : Nat) (p : Path) : legal h (word p) ↔ Walk 0 h p := by
  induction p generalizing h with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [word,rise,down,ih,Walk,show h+(a+1)-(b+1)=h+a-b by omega]
    grind

theorem runWt (n) (w : Word) :
    wt (run false n w)=wt w ∧ wt (run true n w)=n+wt w := by
  induction n <;> simp_all [run,wt] <;> omega

theorem wordWt (p : Path) : wt (word p)=up p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [word,up,(runWt _ _).2,(runWt _ _).1,ih]

theorem word_empty (p : Path) : word p=[] ↔ p=[] := by
  cases p <;> simp [word,run]

theorem dyck_iff (n : Nat) (p : Path) : DyckWord n (word p) ↔ Good n p := by
  simp only [DyckWord,Good,Ne,word_empty,wordWt,reads]

theorem parse (w : Word) (h : Nat) (t : legal h w) :
    ∃ b p, w=run false b (word p) := by
  induction w generalizing h with
  | nil => exact ⟨0,[],rfl⟩
  | cons x w ih =>
    cases x with
    | false =>
      obtain ⟨b,p,e⟩ := ih (h-1) t.2
      exact ⟨b+1,p,by rw [e]; rfl⟩
    | true =>
      obtain ⟨b,p,e⟩ := ih (h+1) t
      subst w
      cases b with
      | succ b => exact ⟨0,(0,b)::p,rfl⟩
      | zero =>
        cases p with
        | nil => simp [legal,run,word] at t
        | cons z p =>
          obtain ⟨a,b⟩ := z
          exact ⟨0,(a+1,b)::p,rfl⟩

theorem encode {w n} (d : DyckWord n w) : ∃ p, Good n p ∧ word p=w := by
  obtain ⟨b,p,rfl⟩ := parse w 0 d.2.2
  cases b with
  | zero => exact ⟨p,(dyck_iff n p).mp d,rfl⟩
  | succ b => have := d.2.2; simp [run,legal] at this

theorem run_unique {a b} {x y : Word} {c : Bool}
    (m : ∀ t, x≠c::t) (n : ∀ t, y≠c::t)
    (e : run c a x=run c b y) : a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl,e⟩
    | succ b => exact False.elim (m _ e)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (n _ e.symm)
    | succ b =>
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj e).2
      exact ⟨rfl,rfl⟩

theorem noDown (p : Path) (w : Word) : word p≠false::w := by
  cases p <;> simp [word,run]

theorem unique_word {p q : Path} (e : word p=word q) : p=q := by
  induction p generalizing q with
  | nil => exact ((word_empty q).mp e.symm).symm
  | cons x p ih =>
    cases q with
    | nil => exact (word_empty _).mp e
    | cons y q =>
      obtain ⟨a,b⟩ := x
      obtain ⟨c,d⟩ := y
      rw [word,word] at e
      obtain ⟨u,v⟩ := run_unique (by simp [run]) (by simp [run]) e
      obtain ⟨s,t⟩ := run_unique (noDown p) (noDown q) v
      simp [Nat.succ.inj u,Nat.succ.inj s,ih t]

def ok : Word → Prop
 | true::true::false::false::_ => False
 | _ => True

def avoids : Word → Prop
 | [] => True
 | b::w => ok (b::w) ∧ avoids w

theorem skipDown (b) (w : Word) : avoids (run false b w) ↔ avoids w := by
  induction b <;> simp_all [run,avoids,ok]

theorem skipUp (a) (w : Word) : avoids (run true (a+2) w) ↔ avoids (true::true::w) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [run,avoids]
    exact ⟨fun h => ih.mp h.2,fun h => ⟨by simp [run,ok],ih.mpr h⟩⟩

theorem avoids_iff (p : Path) : avoids (word p) ↔ Tight p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [word,Tight]
    cases a with
    | zero =>
      rw [run,run,avoids]
      have h : ok (true::run false (b+1) (word p)) := by simp [run,ok]
      simp only [h,true_and,skipDown,ih,true_or]
    | succ a =>
      rw [skipUp,avoids,avoids,skipDown,ih]
      cases b with
      | zero => cases p <;> simp [word,run,ok]
      | succ b => simp [run,ok]
end MW
