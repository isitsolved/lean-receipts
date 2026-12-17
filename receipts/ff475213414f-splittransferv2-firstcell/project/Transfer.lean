import JointCopies
set_option autoImplicit false
namespace JointLift
universe u v
variable {X : Type u} {I : Type v} [Zero X] [Sub X]

def gap (T S : EndSub X) (x : X) := T.act x - S.act x

/-- S is scalar multiplication by a square root of the rational eigenvalue.
The invariant sum and product impose the last two equations on x. -/
theorem split_gap (T U S : EndSub X) (x : X)
    (diag : ∀ y : X, y-y=0)
    (flip : ∀ a b : X, a-b=b-a)
    (ts : T.act (S.act x)=S.act (T.act x))
    (same : T.act x=U.act x)
    (prod : T.act (U.act x)=S.act (S.act x)) :
    gap T S (gap T S x)=0 := by
  have sq : T.act (T.act x)=S.act (S.act x) := by
    rw [← same] at prod
    exact prod
  unfold gap
  rw [EndSub.sub,EndSub.sub,sq,ts,flip (S.act (S.act x)),diag]

omit [Zero X] in
theorem commute_gap (T U S R : EndSub X)
    (sw : ∀ a b c d : X, (a-b)-(c-d)=(a-c)-(b-d))
    (tu : ∀ x, T.act (U.act x)=U.act (T.act x))
    (tr : ∀ x, T.act (R.act x)=R.act (T.act x))
    (su : ∀ x, S.act (U.act x)=U.act (S.act x))
    (sr : ∀ x, S.act (R.act x)=R.act (S.act x)) (x : X) :
    gap T S (gap U R x)=gap U R (gap T S x) := by
  simp only [gap,EndSub.sub]
  rw [tu,tr,su,sr,sw]

omit [Sub X] in
/-- At each step pass to a nonzero vector, preserving every equation
already imposed. This does not require the operators to be semisimple. -/
theorem refine_gaps (D : I → X → X) (zero : ∀ i, D i 0=0)
    (comm : ∀ i j x, D i (D j x)=D j (D i x))
    (l : List I) (x : X) (nz : x≠0)
    (sq : ∀ i ∈ l, D i (D i x)=0) :
    ∃ y : X, y≠0 ∧ (∀ i ∈ l, D i y=0) ∧ (∀ i, D i x=0 → D i y=0) := by
  induction l generalizing x with
  | nil => exact ⟨x,nz,by simp,fun _ e => e⟩
  | cons i l ih =>
    have step : ∃ z, z≠0 ∧ D i z=0 ∧ (∀ j, D j x=0 → D j z=0) ∧
        ∀ j ∈ l, D j (D j z)=0 := by
      by_cases h : D i x=0
      · exact ⟨x,nz,h,fun _ t => t,fun j m => sq j (List.mem_cons_of_mem _ m)⟩
      · refine ⟨D i x,h,sq i (by simp),?_,?_⟩
        · intro j e
          rw [comm j i,e,zero]
        · intro j m
          rw [comm j i x,comm j i,sq j (List.mem_cons_of_mem _ m),zero]
    obtain ⟨z,zn,iz,keep,rest⟩ := step
    obtain ⟨y,yn,done,old⟩ := ih z zn rest
    refine ⟨y,yn,?_,fun j e => old j (keep j e)⟩
    intro j m
    rcases List.mem_cons.mp m with h|h
    · subst j;exact old i iz
    · exact done j h

omit [Sub X] in
theorem finite_intersection (xs : List X) (all : ∀ x, x ∈ xs)
    (P : I → X → Prop)
    (loc : ∀ l : List I, ∃ x : X, x≠0 ∧ ∀ i ∈ l, P i x) :
    ∃ x : X, x≠0 ∧ ∀ i, P i x := by
  classical
  apply Classical.byContradiction
  intro fail
  have avoid (s : List X) : ∃ l : List I, ∀ x ∈ s, x≠0 → ∃ i ∈ l, ¬P i x := by
    induction s with
    | nil => exact ⟨[],by simp⟩
    | cons x s ih =>
      obtain ⟨l,h⟩ := ih
      by_cases hx : x=0
      · refine ⟨l,?_⟩
        intro y m ny
        rcases List.mem_cons.mp m with e|e
        · exact (ny (e.trans hx)).elim
        · exact h y e ny
      · have bad : ∃ i, ¬P i x := by
          apply Classical.byContradiction
          intro good
          exact fail ⟨x,hx,fun i => Classical.byContradiction fun e => good ⟨i,e⟩⟩
        obtain ⟨i,b⟩ := bad
        refine ⟨i::l,?_⟩
        intro y m ny
        rcases List.mem_cons.mp m with e|e
        · subst y; exact ⟨i,by simp,b⟩
        · obtain ⟨j,t,u⟩ := h y e ny
          exact ⟨j,List.mem_cons_of_mem _ t,u⟩
  obtain ⟨l,h⟩ := avoid xs
  obtain ⟨x,n,g⟩ := loc l
  obtain ⟨i,m,b⟩ := h x (all x) n
  exact b (g i m)

omit [Sub X] in
theorem global_transfer (xs : List X) (all : ∀ x, x∈xs)
    (D : I → X → X) (zero : ∀ i, D i 0=0)
    (comm : ∀ i j x, D i (D j x)=D j (D i x))
    (input : ∀ l : List I, ∃ x : X, x≠0 ∧ ∀ i ∈ l, D i (D i x)=0) :
    ∃ y : X, y≠0 ∧ ∀ i, D i y=0 := by
  apply finite_intersection xs all (fun i y => D i y=0)
  intro l
  obtain ⟨x,n,sq⟩ := input l
  obtain ⟨y,yn,h,_⟩ := refine_gaps D zero comm l x n sq
  exact ⟨y,yn,h⟩
/-- The first alternative models an inert place. The second uses the two
invariant operators at a split place. Include both orderings of the pair. -/
theorem simultaneous (xs : List X) (all : ∀ x, x∈xs)
    (diff : ∀ a b : X, a-b=0 ↔ a=b)
    (flip : ∀ a b : X, a-b=b-a)
    (sw : ∀ a b c d : X, (a-b)-(c-d)=(a-c)-(b-d))
    (T S : I → EndSub X)
    (tt : ∀ i j x, (T i).act ((T j).act x)=(T j).act ((T i).act x))
    (ts : ∀ i j x, (T i).act ((S j).act x)=(S j).act ((T i).act x))
    (ss : ∀ i j x, (S i).act ((S j).act x)=(S j).act ((S i).act x))
    (input : ∀ l : List I, ∃ x : X, x≠0 ∧ ∀ i ∈ l,
      (T i).act x=(S i).act x ∨
      ∃ U : EndSub X, (T i).act x=U.act x ∧
        (T i).act (U.act x)=(S i).act ((S i).act x)) :
    ∃ y : X, y≠0 ∧ ∀ i, (T i).act y=(S i).act y := by
  let D (i : I) := gap (T i) (S i)
  have diag (a : X) := (diff a a).mpr rfl
  have vanish (C : EndSub X) : C.act 0=0 := by
    calc C.act 0 = C.act (0-0) := congrArg C.act (diag 0).symm
         _ = 0 := by rw [C.sub,diag]
  have zero (i : I) : D i 0=0 := (diff _ _).mpr ((vanish _).trans (vanish _).symm)
  have comm (i j : I) (x : X) : D i (D j x)=D j (D i x) :=
    commute_gap _ _ _ _ sw (tt i j) (ts i j) (fun u => (ts j i u).symm) (ss i j) x
  have hyp (l : List I) : ∃ x : X, x≠0 ∧ ∀ i ∈ l, D i (D i x)=0 := by
    obtain ⟨x,n,h⟩ := input l
    refine ⟨x,n,?_⟩
    intro i hi
    rcases h i hi with a|⟨U,u,p⟩
    · have eq : D i x=0 := (diff _ _).mpr a
      rw [eq,zero]
    · exact split_gap _ U _ x diag flip (ts i i x) u p
  obtain ⟨y,n,g⟩ := global_transfer xs all D zero comm hyp
  exact ⟨y,n,fun i => (diff _ _).mp (g i)⟩
#print axioms global_transfer
#print axioms simultaneous
end JointLift
