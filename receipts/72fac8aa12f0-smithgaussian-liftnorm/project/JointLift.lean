import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace JointLift
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}

/-- Maximal elements for any transitive relation on an inhabited finite set. -/
theorem maximal (P : X → Prop) (r : X → X → Prop)
    (tr : ∀ a b c, r a b → r b c → r a c)
    (xs : List X) (witness : ∃ x ∈ xs, P x) :
    ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → r x y → r y x := by
  classical
  induction xs with
  | nil => simp at witness
  | cons a xs ih =>
    by_cases h : ∃ x ∈ xs, P x
    · obtain ⟨x,hx,p,m⟩ := ih h
      by_cases good : P a ∧ r x a ∧ ¬r a x
      · refine ⟨a,by simp,good.1,?_⟩
        intro y hy py ay
        rcases List.mem_cons.mp hy with e|e
        · subst y; exact ay
        · exact tr y x a (m y e py (tr x a y good.2.1 ay)) good.2.1
      · refine ⟨x,List.mem_cons_of_mem _ hx,p,?_⟩
        intro y hy py xy
        rcases List.mem_cons.mp hy with e|e
        · subst y; exact Classical.byContradiction fun t => good ⟨py,xy,t⟩
        · exact m y e py xy
    · obtain ⟨x,hx,p⟩ := witness
      rcases List.mem_cons.mp hx with e|e
      · subst x
        refine ⟨a,by simp,p,?_⟩
        intro y hy py ay
        rcases List.mem_cons.mp hy with eq|lt
        · subst y;exact ay
        · exact (h ⟨y,lt,py⟩).elim
      · exact (h ⟨x,e,p⟩).elim

def pow (D : X → X) : Nat → X → X
  | 0, x => x
  | n+1,x => D (pow D n x)

theorem plus (D : X → X) (n k : Nat) (x : X) :
    pow D (n+k) x=pow D k (pow D n x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg D ih

theorem period (xs : List X) (all : ∀ x, x∈xs) (D : X → X) (x : X) :
    ∃ k n, pow D k x=pow D k (pow D (n+1) x) := by
  let R (a b : X) := ∃ i, b=pow D i a
  have tr : ∀ a b c, R a b → R b c → R a c := by
    rintro a b c ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j,(plus D i j _).symm⟩
  obtain ⟨y,_,⟨k,rfl⟩,m⟩ := maximal (R x) R tr xs ⟨x,all x,0,rfl⟩
  obtain ⟨n,t⟩ := m (pow D (k+1) x) (all _) ⟨k+1,rfl⟩ ⟨1,rfl⟩
  refine ⟨k,n,?_⟩
  rw [← plus,show n+1+k=k+1+n by omega,plus D (k+1)]
  exact t

variable [Zero X] [Sub X] [Zero Y] [Sub Y]

/-- Over a finite field, take D_i = T_i - a_i upstairs. The family of indices
may be infinite. The hypothesis on π is only at the target eigenline. -/
theorem joint (xs : List X) (all : ∀ x, x∈xs)
    (subself : ∀ x : X, x-x=0) (subzero : ∀ y : Y, y-0=y)
    (D : I → X → X) (add : ∀ i x y, D i (x-y)=D i x-D i y)
    (comm : ∀ i j x, D i (D j x)=D j (D i x))
    (π : X → Y) (map : ∀ x y, π (x-y)=π x-π y) (z : π 0=0)
    (v : Y) (nz : v≠0) (lift : ∃ x, π x=v)
    (target : ∀ i x, π x=v ∨ π x=0 → π (D i x)=0) :
    ∃ y : X, y≠0 ∧ ∀ i, D i y=0 := by
  have dz (i : I) : D i 0=0 := by
    calc D i 0 = D i (0-0) := congrArg (D i) (subself 0).symm
         _ = 0 := by rw [add,subself]
  have sub (j : I) (k : Nat) (x y : X) :
      pow (D j) k (x-y)=pow (D j) k x-pow (D j) k y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow,pow,pow,ih,add]
  have swap (i j : I) (k : Nat) (x : X) :
      pow (D j) k (D i x)=D i (pow (D j) k x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow,ih,comm,pow]
  let R (x y : X) := ∀ j k, pow (D j) k x=0 → pow (D j) k y=0
  have tr : ∀ x y z, R x y → R y z → R x z :=
    fun _ _ _ a b j k t => b j k (a j k t)
  have step (i : I) (x : X) : R x (D i x) := by
    intro j k h
    rw [swap,h,dz]
  obtain ⟨u,hu⟩ := lift
  obtain ⟨x,_,hx,m⟩ := maximal (fun x => π x=v) R tr xs ⟨u,all u,hu⟩
  have nilp : ∀ i, ∃ k, pow (D i) k x=0 := by
    intro i
    obtain ⟨k,n,h⟩ := period xs all (D i) x
    have kill (r : Nat) : π (pow (D i) (r+1) x)=0 := by
      induction r with
      | zero => exact target i x (.inl hx)
      | succ r ih => exact target i _ (.inr ih)
    have inc (r : Nat) : R x (pow (D i) r x) := by
      induction r with
      | zero => exact fun _ _ t => t
      | succ r ih => exact tr _ _ _ ih (step i _)
    refine ⟨k,m (x-pow (D i) (n+1) x) (all _) ?_ ?_ i k ?_⟩
    · rw [map,kill,subzero,hx]
    · intro j l t
      rw [sub,t,inc (n+1) j l t,subself]
    · rw [sub,← h,subself]
  have xn : x≠0 := by intro e; exact nz (hx.symm.trans ((congrArg π e).trans z))
  obtain ⟨y,_,⟨yn,xy⟩,maxy⟩ := maximal (fun y => y≠0 ∧ R x y) R tr xs
    ⟨x,all x,xn,fun _ _ t => t⟩
  refine ⟨y,yn,?_⟩
  intro i
  apply Classical.byContradiction
  intro hy
  have back := maxy (D i y) (all _) ⟨hy,tr _ _ _ xy (step i y)⟩ (step i y)
  obtain ⟨k,h⟩ := nilp i
  have small (r : Nat) : pow (D i) r y=0 → y=0 := by
    induction r with
    | zero => exact fun t => t
    | succ r ih =>
      intro t
      apply ih
      apply back i r
      rw [swap]
      exact t
  exact yn (small k (xy i k h))
#print axioms joint
end JointLift
