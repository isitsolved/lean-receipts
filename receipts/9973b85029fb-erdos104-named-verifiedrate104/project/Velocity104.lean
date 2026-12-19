import PacketPrice104

/- Derivations on the relative algebraic closure of the two point coordinates.
   No basis, rank, or compatibility hypothesis beyond the indicated independence. -/
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q r c : Pt F} {u x y n : F}
variable {D E M : Motion F}

abbrev frame (k : Chords.Base F) (q : Pt F) := closure (hull k (xy q))

theorem pairSimple (i : InBase k K) (inv : K.inverses) (a : K.mem x) (b : K.mem y) :
    InBase (hull k [x,y]) K := by
  apply hull.inc i inv
  intro z m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> assumption

theorem pairSwap : InBase (hull k [x,y]) (hull k [y,x]) :=
  pairSimple hull.left generated.inv (hull.right (by simp)) hull.head

theorem frame.incl : InBase k (frame k q) := incTrans hull.left closure.incl
theorem frame.fst : (frame k q).mem q.1 := closure.incl hull.head
theorem frame.snd : (frame k q).mem q.2 := closure.incl (hull.right (by simp [xy]))

theorem frame.closed : RelClosed (coefficients (frame k q)) := by
  intro a b v d
  exact Dep.flatten (d.over (B:=frame k q) incId v)

theorem frame.kills (d : Kills k M) (a : M.d q.1=0) (b : M.d q.2=0)
    (ch : CharZero F) : Kills (frame k q) M := by
  intro x mx
  refine closureKilled (D:=M) (H:=hull k (xy q)) ?_ ch mx
  intro y m
  refine m (Jets.constants M) (constantsInv M) ?_
  intro z e
  change M.d z=0
  rcases e with v|v
  · exact d v
  simp only [xy,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl <;> assumption

theorem unstackOne (f : ¬Dep k 0 x) (w : ¬Dep k x y) : ¬Dep k y x :=
  fun e => w (e.exchange f)

structure Axis (k K : Chords.Base F) (q : Pt F) (n : F) (D : Motion F) : Prop where
  fix : Kills k D
  dx : D.d q.1=1
  dy : D.d q.2=0
  dn : D.d n=0
  stable : D.preserves K

theorem Axis.ofFree [IsCharP F 0] (i : InBase k K) (inv : K.inverses)
    (m : K.mem q.1) (v : K.mem q.2) (g : ¬Dep k q.2 q.1) (h : ¬Dep K 0 n) :
    ∃ D : Motion F, Axis k K q n D := by
  have j : InBase (hull k [q.2]) K :=
    hull.inc i inv (fun _ t => (List.mem_singleton.mp t).symm ▸ v)
  obtain ⟨D,d,s,a,b⟩ := Extension.preserving charZero j inv m
    (fun e => g (single_iff.mp e)) h
  exact ⟨D,fun z => d (hull.left z),b,d hull.head,a,s⟩

theorem twoFree [IsCharP F 0] (d : Kills k D) (e : Kills k E)
    (r : D.d p.1*E.d p.2 ≠ D.d p.2*E.d p.1) : PlaneFree k p := by
  constructor
  · intro w
    obtain ⟨z,_,t⟩ := w.slope charZero (S:=frame k p) frame.incl relativeInv frame.fst frame.snd
    have := t D d
    have := t E e
    grind
  · intro w
    obtain ⟨z,_,t⟩ := w.slope charZero (S:=frame k p) frame.incl relativeInv frame.snd frame.fst
    have := t D d
    have := t E e
    grind

def proj (u : F) (p : Pt F) := p.1+u*u*p.2

theorem separate (f : ¬Dep k 0 u) (a : overBase k q) (b : overBase k r)
    (h : proj u q=proj u r) : q=r := by
  unfold proj at h
  by_cases t : q.2-r.2=0
  · apply Prod.ext <;> grind
  exfalso
  apply f
  refine ⟨[q.1-r.1,0,q.2-r.2],?_,⟨q.2-r.2,by simp,t⟩,by simp only [horner];grind⟩
  intro z v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl
  · exact .coeff (k.sub a.1 b.1)
  · exact .zero
  · exact .coeff (k.sub a.2 b.2)

theorem projected (h : Chords.on p c) (r₀ : Chords.tangent p c q r) :
    proj (p.1-c.1) q=proj (p.1-c.1) r := by
  unfold Chords.on at h
  unfold Chords.tangent at r₀
  unfold proj
  grind

theorem evaluated {V : Rigid F} (a : overBase k p) (v : V.over k) : overBase k (V.vel p) :=
  ⟨k.add v.1 (k.mul v.2.2 a.1),k.sub v.2.1 (k.mul v.2.2 a.2)⟩

end UnitCircleNetwork.T4.QE.Velocity
