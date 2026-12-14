import Dyck
set_option autoImplicit false
namespace MW
def dn : Path → Nat
 | [] => 0
 | (_,b)::p => b+1+dn p

@[simp] theorem up_app (p q : Path) : up (p++q)=up p+up q := by
  induction p <;> simp_all [up,Nat.add_assoc]
@[simp] theorem dn_app (p q : Path) : dn (p++q)=dn p+dn q := by
  induction p <;> simp_all [dn,Nat.add_assoc]

/-- Endpoints of peak prefixes, including both external boundaries. -/
def Cut (p : Path) (x y : Nat) := ∃ A B : Path, p=A++B ∧ up A=x ∧ dn A=y
def Sub (p q : Path) := ∀ x y, Cut p x y → Cut q x y
theorem origin (p) : Cut p 0 0 := ⟨[],p,rfl,rfl,rfl⟩
theorem finish (p) : Cut p (up p) (dn p) := ⟨p,[],by simp,rfl,rfl⟩

theorem cut_cons (a b p x y) : Cut ((a,b)::p) x y ↔
    (x=0 ∧ y=0) ∨ ∃ u v, Cut p u v ∧ x=a+1+u ∧ y=b+1+v := by
  constructor
  · rintro ⟨A,B,z,e,f⟩
    cases A with
    | nil => exact .inl ⟨e.symm,f.symm⟩
    | cons w A =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj z
      exact .inr ⟨up A,dn A,⟨A,B,rfl,rfl,rfl⟩,e.symm,f.symm⟩
  · rintro (⟨rfl,rfl⟩|⟨u,v,⟨A,B,rfl,rfl,rfl⟩,rfl,rfl⟩)
    · exact origin _
    exact ⟨(a,b)::A,B,rfl,rfl,rfl⟩

theorem cut_pos {p x y} (c : Cut p x y) : (x=0 ∧ y=0) ∨ (0<x ∧ 0<y) := by
  obtain ⟨A,B,_,rfl,rfl⟩ := c
  cases A <;> simp [up,dn] <;> omega

theorem cut_add {p x y} (a b) (c : Cut p x y) :
    Cut ((a,b)::p) (a+1+x) (b+1+y) := (cut_cons ..).mpr (.inr ⟨_,_,c,rfl,rfl⟩)

theorem cut_drop {a b p x y} (c : Cut ((a,b)::p) (a+1+x) (b+1+y)) : Cut p x y := by
  rcases (cut_cons ..).mp c with h|⟨u,v,h,e,f⟩
  · omega
  rwa [show x=u by omega,show y=v by omega]

theorem firstCut (a b p) : Cut ((a,b)::p) (a+1) (b+1) := cut_add a b (origin p)

theorem sub_pre {p q} (a b) (s : Sub p q) : Sub ((a,b)::p) ((a,b)::q) := by
  intro x y c
  rcases (cut_cons ..).mp c with ⟨rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩
  · exact origin _
  exact cut_add a b (s u v h)

theorem sub_post {a b p q} (s : Sub ((a,b)::p) ((a,b)::q)) : Sub p q :=
  fun _ _ c => cut_drop (s _ _ (cut_add a b c))

theorem first_le {a b c d p q} (s : Sub ((a,b)::p) ((c,d)::q)) :
    (c=a ∧ d=b) ∨ (c<a ∧ d<b) := by
  rcases (cut_cons ..).mp (s _ _ (firstCut a b p)) with h|⟨u,v,h,e,f⟩
  · omega
  have := cut_pos h
  omega

theorem sub_antisymm {p q} (a : Sub p q) (b : Sub q p) (e : up p=up q) : p=q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [up] <;> omega
  | cons x p ih =>
    obtain ⟨u,v⟩ := x
    cases q with
    | nil => simp [up] at e <;> omega
    | cons y q =>
      obtain ⟨c,d⟩ := y
      have := first_le a
      have := first_le b
      have ec : c=u := by omega
      have ed : d=v := by omega
      subst c; subst d
      rw [ih (sub_post a) (sub_post b) (by simpa [up] using e)]

/-- No refinement can fit more peaks than the sum of the two-run minima. -/
theorem capacity {p q} (s : Sub p q) (e : up p=up q) (f : dn p=dn q) :
    q.length ≤ units p := by
  induction q generalizing p with
  | nil => simp
  | cons y q ih =>
    obtain ⟨c,d⟩ := y
    cases p with
    | nil => simp [up] at e <;> omega
    | cons x p =>
      obtain ⟨a,b⟩ := x
      simp only [up,dn] at e f
      simp only [units,List.length_cons]
      rcases first_le s with ⟨rfl,rfl⟩|⟨u,v⟩
      · have := ih (sub_post s) (by omega) (by omega); omega
      have r : Sub ((a-c-1,b-d-1)::p) q := by
        intro x y z
        rcases (cut_cons ..).mp z with ⟨rfl,rfl⟩|⟨m,n,h,j,k⟩
        · exact origin _
        apply cut_drop (a:=c) (b:=d)
        rw [show c+1+x=a+1+m by omega,show d+1+y=b+1+n by omega]
        exact s _ _ (cut_add a b h)
      have := ih r (by rw [up]; omega) (by rw [dn]; omega)
      rw [units] at this
      omega

theorem Match.refines {p q s} (m : Match p q s) : Sub p q ∧ dn p=dn q := by
  induction m with
  | empty => exact ⟨fun _ _ z => z,rfl⟩
  | keep _ _ ih => exact ⟨sub_pre _ _ ih.1,by simp [dn,ih.2]⟩
  | @add a b p q s m ih =>
    constructor
    · intro x y c
      rcases (cut_cons ..).mp c with ⟨rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩
      · exact origin _
      rw [show a+1+1+u=0+1+(a+1+u) by omega,show b+1+1+v=0+1+(b+1+v) by omega]
      exact cut_add _ _ (ih.1 _ _ (cut_add a b h))
    have z := ih.2
    simp only [dn] at z ⊢
    omega
end MW
