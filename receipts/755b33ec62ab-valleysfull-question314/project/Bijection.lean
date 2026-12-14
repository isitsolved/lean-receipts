import Peaks
set_option autoImplicit false
namespace MW

inductive Match : Path → Path → List Bool → Prop
 | empty : Match [] [] []
 | keep {a b p q s} : (a=0 ∨ b=0) → Match p q s →
     Match ((a,b)::p) ((a,b)::q) (push a b q s)
 | add {a b p q s} : Match ((a,b)::p) q s →
     Match ((a+1,b+1)::p) ((0,0)::q) (true::s)

theorem Match.nil_iff {p q s} (m : Match p q s) : p=[] ↔ q=[] := by
  cases m <;> simp

theorem Match.fwd {p q s} (m : Match p q s) : expand p=q ∧ marks p=s := by
  induction m with
  | empty => simp [expand,marks]
  | @keep a b p q s h m ih =>
    have e := m.nil_iff
    rcases h with rfl|rfl <;> simp [expand,marks,ih.1,ih.2,push,e]
  | add m ih => rw [expand,marks,ih.1,ih.2]; simp

theorem Match.back {p q s} (m : Match p q s) : glue q s=p := by
  induction m with
  | empty => rfl
  | @keep a b p q s h m ih =>
    by_cases c : a=0 ∧ b=0 ∧ q≠[]
    · obtain ⟨rfl,rfl,n⟩ := c
      simp [glue,push,n,ih]
    simp [glue,push,c,ih]
  | @add a b p q s m ih =>
    have n : q ≠ [] := fun t => by have := m.nil_iff.mpr t; contradiction
    simp [glue,n,ih,inc]

theorem forward (p : Path) : Match p (expand p) (marks p) := by
  induction p using expand.induct with
  | case1 => rw [expand,marks]; exact .empty
  | case2 a b p ih => rw [expand,marks]; exact .add ih
  | case3 a b p h ih =>
    have t : a=0 ∨ b=0 := by cases a <;> cases b <;> simp_all
    have e := ih.nil_iff
    have z := Match.keep t ih
    unfold push at z
    simp only [Ne,← e] at z
    rcases t with rfl|rfl <;> simpa [expand,marks,push,Ne] using z

theorem backward {q : Path} {s : List Bool} (t : Tight q) (l : s.length=suc q) :
    ∃ p, Match p q s := by
  induction q generalizing s with
  | nil =>
    simp [suc] at l
    exact ⟨[],l.symm ▸ Match.empty⟩
  | cons x q ih =>
    obtain ⟨a,b⟩ := x
    rw [Tight] at t
    rw [suc] at l
    split at l
    · rename_i h
      obtain ⟨rfl,rfl,g⟩ := h
      cases s with
      | nil => simp at l; omega
      | cons c s =>
        obtain ⟨p,m⟩ := ih (s:=s) t.2 (by simp at l; omega)
        cases c with
        | false =>
          exact ⟨(0,0)::p,by simpa [push,g] using (Match.keep (a:=0) (b:=0) (.inl rfl) m)⟩
        | true =>
          cases p with
          | nil => exact False.elim (g (m.nil_iff.mp rfl))
          | cons y p =>
            obtain ⟨u,v⟩ := y
            exact ⟨_,Match.add m⟩
    · rename_i h
      obtain ⟨p,m⟩ := ih (s:=s) t.2 (by omega)
      exact ⟨(a,b)::p,by simpa [push,h] using Match.keep t.1 m⟩

/-- The nonzero changes of height between successive valley endpoints. -/
def jumps : Path → List Int
 | [] => []
 | (a,b)::p => if a=b then jumps p else ((a:Int)-b)::jumps p

theorem Match.profile {p q s} (m : Match p q s) :
    up p = up q ∧ jumps p = jumps q ∧ ∀ h e, Walk e h p ↔ Walk e h q := by
  induction m with
  | empty => simp
  | @keep a b p q s h m ih =>
    simp only [up,jumps,Walk,ih.1,ih.2.1,ih.2.2]
    simp
  | @add a b p q s m ih =>
    obtain ⟨u,j,w⟩ := ih
    refine ⟨?_,?_,?_⟩
    · simp only [up] at u ⊢
      omega
    · simp [jumps] at j ⊢
      rw [show (a:Int)+1-(b+1)=a-b by omega]; exact j
    intro h e
    specialize w h e
    simp [Walk] at w ⊢
    rw [show h+(a+1)-(b+1)=h+a-b by omega,show b+1≤h+(a+1) ↔ b≤h+a by omega]
    exact w

theorem Match.stats {p q s} (m : Match p q s) :
    Tight q ∧ s.length=suc q ∧ units p=q.length ∧ p.length+wt s=q.length := by
  induction m with
  | empty => simp [Tight,suc,units,wt]
  | @keep a b p q s h m ih =>
    obtain ⟨t,l,u,v⟩ := ih
    refine ⟨⟨h,t⟩,?_,?_,?_⟩
    · simp only [suc,push]; split <;> simp [l,Nat.add_comm]
    · simp only [units,List.length_cons]; omega
    · simp only [List.length_cons,push]; split <;> first | omega | simp [wt]; omega
  | @add a b p q s m ih =>
    have n : q ≠ [] := fun t => by have := m.nil_iff.mpr t; contradiction
    obtain ⟨t,l,u,v⟩ := ih
    simp only [units,List.length_cons] at u v
    refine ⟨⟨.inl rfl,t⟩,?_,?_,?_⟩
    · simp [suc,n,l,Nat.add_comm]
    · simp only [units,List.length_cons]; omega
    · simp [wt]; omega

theorem Match.good {p q s} (m : Match p q s) (n : Nat) : Good n p ↔ Good n q := by
  simp only [Good,Ne,m.nil_iff,m.profile.1,m.profile.2.2]

theorem bijection (p : Path) (q : Path) (s : List Bool) :
    (expand p=q ∧ marks p=s) ↔ (Tight q ∧ s.length=suc q ∧ glue q s=p) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    have m := forward p
    exact ⟨m.stats.1,m.stats.2.1,m.back⟩
  · rintro ⟨t,l,rfl⟩
    obtain ⟨x,m⟩ := backward t l
    rw [m.back]
    exact m.fwd
end MW
