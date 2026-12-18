import Dom

/-! If no two closed neighbourhoods cover 2d+1 vertices, every non-edge
has two common neighbours. This allows arbitrary pairs to be dominated together. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def Rich (A : S α) := ∀ ⦃x y⦄, A x → A y → x ≠ y → ¬G.E x y →
    2 ≤ G.c (G.nb A x ∩ₛ G.nb A y)

theorem rich {A : S α} {d : Nat} (lo : G.Low A d)
    (small : ∀ I, I ⊑ A → G.c I = 2 → G.c (A ∩ₛ G.taken I) ≤ 2*d) : G.Rich A := by
  intro x y ax ay xy ne
  let N := G.nb A x ∪ₛ G.nb A y
  have j : two x y ⊑ A := by intro z h; rcases h with rfl | rfl <;> assumption
  have p : N ⊑ (A ∩ₛ G.taken (two x y)) := by
    intro z h; rcases h with h|h
    · exact ⟨h.1,x,Or.inl rfl,Or.inr h.2⟩
    · exact ⟨h.1,y,Or.inr rfl,Or.inr h.2⟩
  have q : two x y ⊑ (A ∩ₛ G.taken (two x y)) := fun _ h => ⟨j h,G.self h⟩
  have sep : apart N (two x y) := by
    intro z h r; rcases r with rfl|rfl
    · exact h.elim (fun u => G.irr _ u.2) (fun u => ne (G.sym u.2))
    · exact h.elim (fun u => ne u.2) (fun u => G.irr _ u.2)
  have ub := Nat.le_trans (G.disle p q sep) (small _ j (G.twoc xy))
  rw [G.twoc xy] at ub; unfold N at ub
  have := G.add (G.nb A x) (G.nb A y)
  have : d ≤ G.c (G.nb A x) := lo ax; have : d ≤ G.c (G.nb A y) := lo ay; omega

theorem double {A : S α} (r : G.Rich A) (Q : S α) (s : Q ⊑ A) :
    ∃ D, G.Dom Q D ∧ 2 * G.c D ≤ G.c Q + 1 := by
  by_cases sm : G.c Q ≤ 1
  · exact ⟨Q,fun _ q => G.self q,by omega⟩
  obtain ⟨x,qx⟩ := G.somev (A:=Q) (by omega)
  have := G.drop qx
  obtain ⟨y,qy,yx⟩ := G.somev (A:= Q ∖ₛ one x) (by omega)
  change y ≠ x at yx
  have pair : ∃ z, G.sees z y ∧ G.sees z x := by
    by_cases e : G.E y x
    · exact ⟨y,Or.inl rfl,Or.inr e⟩
    · have := r (s qy) (s qx) yx e
      obtain ⟨w,a,b⟩ := G.somev (A:=G.nb A y ∩ₛ G.nb A x) (by omega)
      exact ⟨w,Or.inr (G.sym a.2),Or.inr (G.sym b.2)⟩
  obtain ⟨z,zy,zx⟩ := pair
  have cnt := G.drop2 qy qx yx
  obtain ⟨D,dom,bd⟩ := double r (Q ∖ₛ two y x) (fun _ q => s q.1)
  refine ⟨D ∪ₛ one z,?_,by have := G.push D z; omega⟩
  intro t qt; by_cases e : two y x t
  · refine ⟨z,Or.inr rfl,?_⟩; rcases e with rfl | rfl <;> assumption
  · exact G.domL (dom ⟨qt,e⟩)
termination_by G.c Q
decreasing_by omega

theorem ext3 {A I R : S α} (r : G.Rich A) (s : R ⊑ A) (d : G.Dom (A ∖ₛ R) I)
    {z : α} (b : 3 ≤ G.c (R ∩ₛ G.sees z)) :
    ∃ D, G.Dom A D ∧ 2 * G.c D ≤ 2 * G.c I + G.c R := by
  obtain ⟨F,f,c⟩ := G.double r (R ∖ₛ G.sees z) (fun _ u => s u.1)
  refine ⟨I ∪ₛ (F ∪ₛ one z),?_,?_⟩
  · intro x ax; by_cases e : R x
    · by_cases zx : G.sees z x
      · exact ⟨z,Or.inr (Or.inr rfl),zx⟩
      · exact G.domR (G.domL (f ⟨e,zx⟩))
    · exact G.domL (d ⟨ax,e⟩)
  · have := G.part R (G.sees z); have := G.bound I (F ∪ₛ one z); have := G.push F z; omega

theorem coverPair {A : S α} {x y : α} (ax : A x) (ay : A y)
    (e : G.E x y) (tf : G.TF) :
    G.c (A ∩ₛ G.taken (two x y)) = G.degree A x + G.degree A y := by
  have p : apart (G.nb A x) (G.nb A y) := fun _ a b => tf e b.2 (G.sym a.2)
  unfold degree; rw [← G.sep p]; apply G.exte; intro z
  constructor
  · rintro ⟨az,w,(rfl|rfl),wz⟩
    · rcases wz with rfl|h; exact Or.inr ⟨ax,G.sym e⟩; exact Or.inl ⟨az,h⟩
    · rcases wz with rfl|h; exact Or.inl ⟨ay,e⟩; exact Or.inr ⟨az,h⟩
  · intro h; rcases h with a|b
    · exact ⟨a.1,x,Or.inl rfl,Or.inr a.2⟩
    · exact ⟨b.1,y,Or.inr rfl,Or.inr b.2⟩

end
end DMatch.Graph
