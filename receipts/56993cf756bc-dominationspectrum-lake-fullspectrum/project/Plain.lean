import Charges

/-! The deficit-two theorem, without a prescribed vertex. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- With d-1 cut neighbours of a single vertex, we can exchange these neighbours
for that vertex. Every isolated remainder vertex still has a retained neighbour. -/
theorem largeCut {K D : S α} {d : Nat} {v : α} (lo : G.Low allV d) (hd : 1 ≤ d)
    (hit : d-1 ≤ G.degree K v) (liveD : G.Dom (G.live (allV ∖ₛ K)) D) :
    ∃ F, G.Dom allV F ∧ G.c F + d ≤ G.c D + G.c K + 2 := by
  obtain ⟨T,sub,sz⟩ := G.pick (A:=G.nb K v) hit
  have tk : T ⊑ K := fun _ t => (sub t).1
  let F := D ∪ₛ ((K ∖ₛ T) ∪ₛ one v)
  refine ⟨F,?_,?_⟩
  · intro x _
    by_cases kx : K x
    · by_cases tx : T x
      · exact ⟨v,Or.inr (Or.inr rfl),Or.inr (sub tx).2⟩
      · exact G.self (Or.inr (Or.inl ⟨kx,tx⟩))
    by_cases lx : G.live (allV ∖ₛ K) x
    · exact G.domL (liveD lx)
    apply Classical.byContradiction; intro no
    have lim : G.nb allV x ⊑ T := by
      intro y ny; apply Classical.byContradiction; intro nt
      have ky : K y := Classical.byContradiction (fun h => lx ⟨⟨trivial,kx⟩,y,⟨trivial,h⟩,ny.2⟩)
      exact no ⟨y,Or.inr (Or.inl ⟨ky,nt⟩),Or.inr (G.sym ny.2)⟩
    have := G.mono lim; have : d ≤ G.c (G.nb allV x) := lo trivial; omega
  · unfold F; have := G.sumdiff tk; have := G.bound D ((K ∖ₛ T) ∪ₛ one v)
    have := G.push (K ∖ₛ T) v; omega

/-- We keep the sharper bound when d = 1, useful when a vertex must be added. -/
theorem plainAt {M : S α} {d : Nat} (lo : G.Low allV d) (hd : 1 ≤ d)
    (m : G.Best allV M) (gap : G.c M + 2 ≤ G.c allV) :
    ∃ D, G.Dom allV D ∧ 2*G.c D + 2*(d-2) ≤ G.c M := by
  obtain ⟨K,P,p,l,cost⟩ := G.cut m
  let A := allV ∖ₛ K
  have split : G.c A + G.c K = G.c allV := G.sumdiff (fun _ _ => trivial)
  have exA : ∃ x, A x := G.somev (by omega)
  obtain ⟨v,av,mx⟩ := maxBy A (G.degree K) exA (G.c K)
    (fun _ _ => G.mono (fun _ h => h.1))
  let a := G.degree K v
  have ak : a ≤ G.c K := G.mono (A:=G.nb K v) (fun _ h => h.1)
  let b := d-a
  have lower : G.Low A b := G.remainderLow lo mx
  have cl : G.Closed A A := ⟨fun _ h => h,fun _ _ _ h _ => h⟩
  obtain ⟨D,dom,dv,charge⟩ := G.budget lower v l p A cl
  have cm : G.c (A ∩ₛ P) ≤ G.c P := G.mono (fun _ h => h.2)
  by_cases small : d = 1
  · refine ⟨D ∪ₛ K,?_,by have := G.bound D K; omega⟩
    intro x _; by_cases kx : K x
    · exact G.self (Or.inr kx)
    obtain ⟨y,_,xy⟩ := G.near (v:=x) lo trivial hd
    by_cases ky : K y
    · exact ⟨y,Or.inr ky,Or.inr (G.sym xy)⟩
    · exact G.domL (dom ⟨⟨trivial,kx⟩,y,⟨trivial,ky⟩,xy⟩)
  by_cases hi : d-1 ≤ a
  · obtain ⟨F,f,c⟩ := G.largeCut lo hd (v:=v) hi dom
    exact ⟨F,f,by omega⟩
  have de : d=a+b := by unfold b; omega
  have hb : 2 ≤ b := by omega
  have t : G.Dom A D := fun _ ax => dom ⟨ax,G.near lower ax (by omega)⟩
  by_cases mid : b = 2
  · have nv : G.nb K v ⊑ K := fun _ h => h.1
    refine ⟨D ∪ₛ (K ∖ₛ G.nb K v),?_,?_⟩
    · intro x _; by_cases kx : K x
      · by_cases h : G.nb K v x
        · exact ⟨v,Or.inl (dv mid av),Or.inr h.2⟩
        · exact G.self (Or.inr ⟨kx,h⟩)
      · exact G.domL (t ⟨trivial,kx⟩)
    · have sz : G.c (K ∖ₛ G.nb K v) + a = G.c K := G.sumdiff nv
      have := G.bound D (K ∖ₛ G.nb K v); omega
  have holes := G.part A P
  obtain ⟨F,f,fc⟩ := G.pack l p A cl (G.payHigh lower (by omega))
  have plenty : G.c K + 2 ≤ G.c (A ∖ₛ P) := by omega
  have floor : b-2 ≤ save b := by unfold save; omega
  have extra := Nat.mul_le_mul_left (save b) plenty
  rw [Nat.mul_add] at extra
  have base := Nat.mul_le_mul_right (G.c K) (show 2 ≤ save b by unfold save; omega)
  refine ⟨F ∪ₛ K,?_,by have := G.bound F K; omega⟩
  intro x _; by_cases kx : K x
  · exact G.self (Or.inr kx)
  · exact G.domL (f ⟨⟨trivial,kx⟩,id⟩)

theorem positiveDegree (ne : ∃ x : α, allV x) (ni : ∀ x, ∃ y, G.E x y) :
    G.Low allV G.minDegree ∧ 1 ≤ G.minDegree := by
  obtain ⟨lo,x,mn⟩ := G.minimum ne
  obtain ⟨y,e⟩ := ni x
  refine ⟨lo,?_⟩
  rw [← mn]; exact G.pos (A:=G.nb allV x) (x:=y) ⟨trivial,e⟩

/-- Unrooted deficit theorem, stated for a finite simple graph with an enumeration. -/
theorem deficit (ne : ∃ x : α, allV x) (ni : ∀ x, ∃ y, G.E x y)
    (gap : ∀ L, G.IsMatching L → 2*L.length + 2 ≤ G.c allV) :
    ∃ (D : S α) (M : List (α × α)), G.Dom allV D ∧ G.IsMatching M ∧
      G.c D + G.minDegree ≤ M.length + 2 := by
  obtain ⟨lo,hd⟩ := G.positiveDegree ne ni
  obtain ⟨P,p⟩ := G.best allV
  obtain ⟨L,m,_,cnt⟩ := G.realize p.1
  have gapL := gap L m
  obtain ⟨D,dom,c⟩ := G.plainAt lo hd p (by omega)
  exact ⟨D,L,dom,m,by omega⟩

end
end DMatch.Graph
