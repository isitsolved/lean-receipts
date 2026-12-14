import Shape
set_option autoImplicit false
namespace MW
def mirror : Path → Path
 | [] => []
 | (x,y)::p => mirror p ++ [(y,x)]

@[simp] theorem mirror_app (p q : Path) : mirror (p++q) = mirror q ++ mirror p := by
  induction p <;> simp_all [mirror]
@[simp] theorem twice (p) : mirror (mirror p)=p := by
  induction p <;> simp_all [mirror]
@[simp] theorem mirror_len (p) : (mirror p).length=p.length := by
  induction p <;> simp_all [mirror]
@[simp] theorem mirror_up (p) : up (mirror p)=dn p := by
  induction p <;> simp_all [mirror,dn,up,Nat.add_comm]
@[simp] theorem mirror_dn (p) : dn (mirror p)=up p := by
  induction p <;> simp_all [mirror,dn,up,Nat.add_comm]
@[simp] theorem units_app (p q : Path) : units (p++q)=units p+units q := by
  induction p <;> simp_all [units,Nat.add_assoc]
@[simp] theorem mirror_units (p) : units (mirror p)=units p := by
  induction p <;> simp_all [mirror,units,Nat.add_comm,Nat.min_comm]
@[simp] theorem tight_app (p q : Path) : Tight (p++q) ↔ Tight p ∧ Tight q := by
  induction p <;> simp_all [Tight,and_assoc]
@[simp] theorem mirror_tight (p) : Tight (mirror p) ↔ Tight p := by
  induction p <;> simp_all [mirror,Tight,and_comm,or_comm]

theorem mirror_sub {p q} (s : Sub p q) (e : up p=up q) (f : dn p=dn q) :
    Sub (mirror p) (mirror q) := by
  rintro _ _ ⟨A,B,z,rfl,rfl⟩
  have g : p=mirror B++mirror A := by simpa using congrArg mirror z
  subst p
  obtain ⟨C,D,w,u,v⟩ := s (dn B) (up B) ⟨mirror B,mirror A,rfl,mirror_up B,mirror_dn B⟩
  subst q
  simp only [up_app,dn_app,mirror_up,mirror_dn] at e f
  exact ⟨mirror D,mirror C,mirror_app _ _,by rw [mirror_up]; omega,by rw [mirror_dn]; omega⟩

def SafeAt (a b x y : Nat) (p : Path) :=
  ∀ u v, Cut p u v → b*(y+v) ≤ a*(x+u)

theorem safe_cons (a b x y d f p) : SafeAt a b x y ((d,f)::p) ↔
    b*y ≤ a*x ∧ SafeAt a b (x+(d+1)) (y+(f+1)) p := by
  constructor
  · intro h
    exact ⟨h _ _ (origin _),fun u v c => by
      simpa only [Nat.add_assoc] using h _ _ (cut_add d f c)⟩
  · rintro ⟨l,h⟩ u v c
    rcases (cut_cons ..).mp c with ⟨rfl,rfl⟩|⟨r,t,g,rfl,rfl⟩
    · exact l
    simpa only [Nat.add_assoc] using h _ _ g

def Board (a b n : Nat) (p : Path) :=
  p≠[] ∧ up p=b*n ∧ dn p=a*n ∧ SafeAt a b 0 0 p

theorem reflect {a b n p} (d : Board a b n p) : Board b a n (mirror p) := by
  obtain ⟨h,u,v,t⟩ := d
  have l := List.length_pos_iff.mpr h
  refine ⟨List.length_pos_iff.mp (by simpa),by simpa,by simpa,?_⟩
  rintro _ _ ⟨A,B,e,rfl,rfl⟩
  have g : p=mirror B++mirror A := by simpa using congrArg mirror e
  have k := t (dn B) (up B) ⟨mirror B,mirror A,g,mirror_up B,mirror_dn B⟩
  have c : a*up p=b*dn p := by rw [u,v]; ac_rfl
  rw [g,up_app,dn_app,mirror_up,mirror_up,mirror_dn,mirror_dn,Nat.mul_add,Nat.mul_add] at c
  simp only [Nat.zero_add] at k ⊢
  omega

theorem Match.safe {a b p q s} (m : Match p q s) (l : b≤a) (x y : Nat) :
    SafeAt a b x y p ↔ SafeAt a b x y q := by
  induction m generalizing x y with
  | empty => rfl
  | keep _ _ ih => rw [safe_cons,safe_cons,ih]
  | @add d f p q s m ih =>
    rw [safe_cons,safe_cons,← ih,safe_cons]
    rw [show x+(0+1)+(d+1)=x+(d+1+1) by omega,show y+(0+1)+(f+1)=y+(f+1+1) by omega]
    simp only [Nat.mul_add,Nat.mul_one]
    grind

theorem Match.board {a b n p q s} (m : Match p q s) (l : b≤a) :
    Board a b n p ↔ Board a b n q := by
  simp only [Board,Ne,m.nil_iff,m.profile.1,m.refines.2,m.safe l]

theorem attain {a b n p} (d : Board a b n p) :
    ∃ q, Board a b n q ∧ Sub p q ∧ q.length=units p := by
  by_cases l : b≤a
  · have m := forward p
    exact ⟨_,(m.board l).mp d,m.refines.1,m.stats.2.2.1.symm⟩
  have m := forward (mirror p)
  refine ⟨mirror (expand (mirror p)),reflect ((m.board (by omega)).mp (reflect d)),?_,?_⟩
  · simpa only [twice] using mirror_sub m.refines.1 m.profile.1 m.refines.2
  · rw [mirror_len,← m.stats.2.2.1,mirror_units]
end MW
