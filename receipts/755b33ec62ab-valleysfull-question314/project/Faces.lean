import Slope
set_option autoImplicit false
namespace MW
abbrev Vertices := Nat × Nat → Prop
def V (p : Path) : Vertices := fun z => z ∈ valleys 0 0 p
def Within (S T : Vertices) := ∀ z, S z → T z

theorem up_zero (p : Path) : up p=0 ↔ p=[] := by
  cases p <;> simp [up] <;> omega

theorem interior (p : Path) (h k x y : Nat) :
    (x,y) ∈ valleys h k p ↔
    ∃ u v, Cut p u v ∧ 0<u ∧ u<up p ∧ x=h+u ∧ y=k+v := by
  induction p generalizing h k with
  | nil => simp [valleys,up]
  | cons z p ih =>
    obtain ⟨a,b⟩ := z
    rw [valleys,up]
    by_cases e : p=[]
    · subst p
      simp only [if_true,List.not_mem_nil,up,cut_cons]
      rw [false_iff]
      rintro ⟨u,v,c,t,f,_,_⟩
      rcases c with s|⟨d,r,_,j,_⟩ <;> omega
    rw [if_neg e,List.mem_cons,ih]
    have n : up p ≠ 0 := mt (up_zero p).mp e
    constructor
    · rintro (g|⟨u,v,c,t,l,rfl,rfl⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
        exact ⟨_,_,firstCut a b p,by omega,by omega,by omega,by omega⟩
      exact ⟨_,_,cut_add a b c,by omega,by omega,by omega,by omega⟩
    · rintro ⟨u,v,c,t,l,rfl,rfl⟩
      rcases (cut_cons ..).mp c with s|⟨d,r,m,j,w⟩
      · omega
      rcases cut_pos m with g|g
      · exact .inl (Prod.ext (by simp; omega) (by simp; omega))
      exact .inr ⟨_,_,m,g.1,by omega,by omega,by omega⟩

theorem v_iff (p x y) : V p (x,y) ↔ Cut p x y ∧ 0<x ∧ x<up p := by
  unfold V
  rw [interior]
  simp
  grind

theorem distinct (p : Path) (h k) : (valleys h k p).Nodup := by
  induction p generalizing h k with
  | nil => simp [valleys]
  | cons z p ih =>
    obtain ⟨a,b⟩ := z
    rw [valleys]
    split
    · simp
    rw [List.nodup_cons,interior]
    refine ⟨?_,ih _ _⟩
    rintro ⟨u,v,_,f,_,t,_⟩
    omega

theorem vertex_count (p : Path) : Counts (V p) (val p) :=
  ⟨_,distinct p 0 0,(coordinates p 0 0).1,fun _ => Iff.rfl⟩

theorem sub_iff {p q} (e : up p=up q) (f : dn p=dn q) :
    Sub p q ↔ Within (V p) (V q) := by
  constructor
  · rintro s ⟨x,y⟩ t
    obtain ⟨c,r,h⟩ := (v_iff ..).mp t
    exact (v_iff ..).mpr ⟨s _ _ c,r,by omega⟩
  intro s x y c
  by_cases g : x=0
  · have := cut_pos c
    rw [g,show y=0 by omega]
    exact origin _
  by_cases h : x<up p
  · exact ((v_iff ..).mp (s _ ((v_iff ..).mpr ⟨c,by omega,h⟩))).1
  obtain ⟨A,B,z,rfl,rfl⟩ := c
  rw [z,up_app] at h
  have b := (up_zero B).mp (by omega)
  subst B
  simp at z
  subst p
  rw [e,f]
  exact finish _

def Complex (a b n : Nat) (S : Vertices) := ∃ p, Board a b n p ∧ S=V p
def Degree (a b n : Nat) (S : Vertices) (i : Nat) :=
  (∃ T, Complex a b n T ∧ Within S T ∧ Counts T i) ∧
  ∀ T j, Complex a b n T → Within S T → Counts T j → j ≤ i

def Cell (a b n i j : Nat) (S : Vertices) :=
  Complex a b n S ∧ Counts S j ∧ Degree a b n S i

theorem board_sub {p q a b n} (d : Board a b n p) (t : Board a b n q) :
    Sub p q ↔ Within (V p) (V q) :=
  sub_iff (d.2.1.trans t.2.1.symm) (d.2.2.1.trans t.2.2.1.symm)

theorem vertex_inj {p q a b n} (d : Board a b n p) (t : Board a b n q)
    (e : V p=V q) : p=q :=
  sub_antisymm ((board_sub d t).mpr (by rw [e]; exact fun _ h => h))
    ((board_sub t d).mpr (by rw [e]; exact fun _ h => h)) (d.2.1.trans t.2.1.symm)

theorem degree_mu {a b n p} (d : Board a b n p) : Degree a b n (V p) (mu p) := by
  constructor
  · obtain ⟨q,t,s,e⟩ := attain d
    exact ⟨V q,⟨q,t,rfl⟩,(board_sub d t).mp s,(vertex_count q).num (by rw [val,mu,e])⟩
  · rintro _ j ⟨q,t,rfl⟩ h c
    rw [c.unique (vertex_count q)]
    have := capacity ((board_sub d t).mpr h) (d.2.1.trans t.2.1.symm)
      (d.2.2.1.trans t.2.2.1.symm)
    exact Nat.sub_le_sub_right this 1

theorem Degree.unique {a b n S i j} (d : Degree a b n S i) (t : Degree a b n S j) : i=j := by
  obtain ⟨P,h,l,c⟩ := d.1
  obtain ⟨Q,g,m,f⟩ := t.1
  exact Nat.le_antisymm (t.2 _ _ h l c) (d.2 _ _ g m f)

def TopFace (a b n : Nat) (S : Vertices) :=
  Complex a b n S ∧ ∀ T, Complex a b n T → Within S T → S=T

theorem tight_size (p : Path) : units p=p.length ↔ Tight p := by
  induction p with
  | nil => simp [units,Tight]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    have := bounds p
    rw [units,List.length_cons,Tight,← ih]
    omega

theorem tight_refine {p q} (t : Tight p) (e : up p=up q) (s : Sub p q) : p=q := by
  induction p generalizing q with
  | nil => exact ((up_zero _).mp e.symm).symm
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [Tight] at t
    cases q with
    | nil => simp [up] at e
    | cons y q =>
      obtain ⟨c,d⟩ := y
      rcases first_le s with ⟨rfl,rfl⟩|h
      · rw [ih t.2 (by simpa [up] using e) (sub_post s)]
      omega

theorem top_iff {a b n p} (d : Board a b n p) :
    TopFace a b n (V p) ↔ avoids (word p) := by
  rw [avoids_iff]
  constructor
  · intro h
    obtain ⟨q,t,s,e⟩ := attain d
    have z := vertex_inj d t (h.2 _ ⟨q,t,rfl⟩ ((board_sub d t).mp s))
    subst q
    exact (tight_size p).mp e.symm
  · intro h
    refine ⟨⟨p,d,rfl⟩,?_⟩
    rintro _ ⟨q,t,rfl⟩ g
    exact congrArg V (tight_refine h (d.2.1.trans t.2.1.symm) ((board_sub d t).mpr g))
end MW
