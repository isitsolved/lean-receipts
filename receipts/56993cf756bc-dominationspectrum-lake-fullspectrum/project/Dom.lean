import Finite

/-! Elementary domination bounds on arbitrary induced subgraphs. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def live (A : S α) : S α := fun x => A x ∧ ∃ y, A y ∧ G.E x y

theorem halfLive (A : S α) : ∃ D, G.Dom (G.live A) D ∧ 2 * G.c D ≤ G.c (G.live A) := by
  let R := G.live A
  let ind : S α → Prop := fun J => J ⊑ R ∧ ∀ x y, J x → J y → ¬ G.E x y
  obtain ⟨J,⟨jr,indj⟩,mx⟩ := maxBy ind G.c ⟨noneV,fun _ h => False.elim h,fun _ _ h => False.elim h⟩
    (G.c R) (fun _ h => G.mono h.1)
  have h1 : G.Dom R J := by
    intro x rx; apply Classical.byContradiction; intro nd
    have jx : ¬J x := fun h => nd (G.self h)
    have nx : ∀ y, J y → ¬G.E y x := fun y jy e => nd ⟨y,jy,Or.inr e⟩
    have h : ind (J ∪ₛ one x) := by
      constructor
      · intro z hz; rcases hz with t|t; exact jr t; rw [show z=x from t]; exact rx
      · intro y z hy hz e
        rcases hy with jy|yx <;> rcases hz with jz|zx
        · exact indj y z jy jz e
        · rw [show z=x from zx] at e; exact nx y jy e
        · rw [show y=x from yx] at e; exact nx z jz (G.sym e)
        · rw [show y=x from yx,show z=x from zx] at e; exact G.irr x e
    have := mx _ h; rw [G.grow jx] at this; omega
  have h2 : G.Dom R (R ∖ₛ J) := by
    intro x rx; by_cases jx : J x
    · obtain ⟨y,ay,e⟩ := rx.2
      exact ⟨y,⟨⟨ay,x,rx.1,G.sym e⟩,fun jy => indj x y jx jy e⟩,Or.inr (G.sym e)⟩
    · exact G.self ⟨rx,jx⟩
  have := G.sumdiff jr
  change ∃ D, G.Dom R D ∧ 2*G.c D ≤ G.c R
  by_cases h : 2*G.c J ≤ G.c R
  · exact ⟨_,h1,h⟩
  · exact ⟨_,h2,by omega⟩

theorem half {A : S α} (h : ∀ x, A x → ∃ y, A y ∧ G.E x y) :
    ∃ D, G.Dom A D ∧ 2*G.c D ≤ G.c A := by
  obtain ⟨D,t,b⟩ := G.halfLive A
  exact ⟨D,fun x a => t ⟨a,h x a⟩, Nat.le_trans b (G.mono (fun _ a => a.1))⟩

def LowFor (Q W : S α) (d : Nat) := ∀ ⦃x⦄, Q x → d ≤ G.c (G.nb W x)

/-- Pair isolated vertices with a common neighbour. A remaining vertex with
no such partner uses a fresh set of at least d neighbours. -/
theorem isolated (Q W : S α) (d : Nat) (h : G.LowFor Q W d) :
    ∃ D t, G.Dom Q D ∧ 2 * G.c D ≤ G.c Q + t ∧ t*d ≤ G.c W := by
  by_cases empty : G.c Q = 0
  · refine ⟨noneV,0,?_,by simp [G.nilc],by simp⟩
    intro x q; have := G.pos q; omega
  obtain ⟨x,qx⟩ := G.somev (A:=Q) (by omega)
  by_cases pair : ∃ y w, Q y ∧ y ≠ x ∧ W w ∧ G.E x w ∧ G.E y w
  · obtain ⟨y,w,qy,yx,_,xw,yw⟩ := pair
    have cnt := G.drop2 qy qx yx
    obtain ⟨D,t,dom,a,b⟩ := isolated (Q ∖ₛ two y x) W d (fun _ r => h r.1)
    refine ⟨D ∪ₛ one w,t,?_,by have := G.push D w; omega,b⟩
    intro z q; by_cases e : two y x z
    · refine ⟨w,Or.inr rfl,Or.inr ?_⟩; rcases e with rfl|rfl; exact G.sym yw; exact G.sym xw
    · exact G.domL (dom ⟨q,e⟩)
  · have cnt := G.drop qx
    have sub : G.nb W x ⊑ W := fun _ z => z.1
    have rem := G.sumdiff sub
    have lo : G.LowFor (Q ∖ₛ one x) (W ∖ₛ G.nb W x) d := by
      intro y r
      apply Nat.le_trans (h r.1)
      apply G.mono; intro z hz
      exact ⟨⟨hz.1,fun v => pair ⟨y,z,r.1,r.2,hz.1,v.2,hz.2⟩⟩,hz.2⟩
    obtain ⟨D,t,dom,a,b⟩ := isolated (Q ∖ₛ one x) (W ∖ₛ G.nb W x) d lo
    refine ⟨D ∪ₛ one x,t+1,?_,by have := G.push D x; omega,?_⟩
    · intro z q; by_cases e : z=x
      · exact G.self (Or.inr e)
      · exact G.domL (dom ⟨q,e⟩)
    · have hx : d ≤ G.c (G.nb W x) := h qx
      rw [Nat.add_mul,Nat.one_mul]; omega
termination_by G.c Q
decreasing_by all_goals omega

/-- Completing a prescribed initial set. Only isolated vertices can have a
cost above one half, and their unused neighbour sets give a charge bound. -/
theorem complete {A I : S α} {d : Nat} (h : G.Low A d) (inc : I ⊑ A) :
    ∃ D t, G.Dom A D ∧ I ⊑ D ∧
    2 * G.c D + G.c (A ∩ₛ G.taken I) ≤ 2 * G.c I + G.c A + t ∧
    t*d + G.c I ≤ G.c (A ∩ₛ G.taken I) := by
  let R := A ∖ₛ G.taken I
  let Q := R ∖ₛ G.live R
  let W := (A ∩ₛ G.taken I) ∖ₛ I
  have b : G.LowFor Q W d := by
    intro x q
    apply Nat.le_trans (h q.1.1)
    apply G.mono; intro y v
    have yi : ¬I y := fun i => q.1.2 ⟨y,i,Or.inr (G.sym v.2)⟩
    have yt : G.taken I y := by
      apply Classical.byContradiction; intro n; exact q.2 ⟨q.1,y,⟨v.1,n⟩,v.2⟩
    exact ⟨⟨⟨v.1,yt⟩,yi⟩,v.2⟩
  obtain ⟨D,t,dq,bc,tw⟩ := G.isolated Q W d b
  obtain ⟨F,df,fc⟩ := G.halfLive R
  have e1 : G.c Q + G.c (G.live R) = G.c R := G.sumdiff (fun _ v => v.1)
  have e2 : G.c (A ∩ₛ G.taken I) + G.c R = G.c A := G.part _ _
  have e3 : G.c W + G.c I = G.c (A ∩ₛ G.taken I) := G.sumdiff (fun _ i => ⟨inc i,G.self i⟩)
  refine ⟨I ∪ₛ (D ∪ₛ F),t,?_,fun _ i => Or.inl i,?_,by omega⟩
  · intro x ax; by_cases t : G.taken I x
    · exact G.domL t
    · have r : R x := ⟨ax,t⟩
      by_cases l : G.live R x
      · exact G.domR (G.domR (df l))
      · exact G.domR (G.domL (dq ⟨r,l⟩))
  · have := G.bound I (D ∪ₛ F); have := G.bound D F; omega

theorem forceOne {A : S α} {v : α} (h : G.Low A 2) (a : A v) :
    ∃ D, G.Dom A D ∧ D v ∧ 2 * G.c D ≤ G.c A := by
  have inc : one v ⊑ A := by intro y e; rw [show y=v from e]; exact a
  obtain ⟨D,t,dom,k,c,b⟩ := G.complete h inc
  have lb := G.up (A:=G.nb A v) (B:= A ∩ₛ G.taken (one v))
    (fun _ r => ⟨r.1,v,rfl,Or.inr r.2⟩) (fun r => G.irr v r.2) ⟨a,G.self rfl⟩
  have d : 2 ≤ G.c (G.nb A v) := h a
  rw [G.onec] at c b
  exact ⟨D,dom,k rfl,by omega⟩

theorem many {A I : S α} {d : Nat} (h : G.Low A d) (hd : 2 ≤ d) (inc : I ⊑ A)
    (size : G.c I = 2) (big : 2*d + 1 ≤ G.c (A ∩ₛ G.taken I)) :
    ∃ D, G.Dom A D ∧ 2 * G.c D + 2*d ≤ G.c A + 4 := by
  obtain ⟨D,t,dom,_,c,b⟩ := G.complete h inc
  refine ⟨D,dom,?_⟩
  have : 2*d+t ≤ G.c (A ∩ₛ G.taken I) := by
    by_cases low : t ≤ 1
    · omega
    · have p := Nat.mul_le_mul_left (t-2) hd
      rw [Nat.sub_mul,Nat.sub_mul] at p
      have p2 := Nat.mul_le_mul_right d (show 2 ≤ t by omega); omega
  omega

end
end DMatch.Graph
