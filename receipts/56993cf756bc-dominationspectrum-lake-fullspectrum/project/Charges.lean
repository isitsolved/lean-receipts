import Degree

/-! Uniform savings for the closed pieces of a loose remainder.  H is an
arbitrary set of vertices already dominated externally.  All costs are doubled. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- A local challenge only on closed, nonempty parts of B. -/
def LocalPay (A B H : S α) (r : Nat) : Prop :=
  ∀ W, W ⊑ B → G.Closed A W → (∃ x, W x) →
    ∃ D, G.Dom (W ∖ₛ H) D ∧ 2*G.c D + r ≤ 2*(G.c W / 2)

/-- On a loose remainder one can charge the savings once per exposed vertex.
No partition or matching formula is postulated. -/
theorem pack {A P H : S α} {r : Nat} (l : G.Loose A) (p : G.Best A P)
    (B : S α) (cl : G.Closed A B) (can : G.LocalPay A B H r) :
    ∃ D, G.Dom (B ∖ₛ H) D ∧ 2*G.c D + r*G.c (B ∖ₛ P) ≤ G.c (B ∩ₛ P) := by
  by_cases pos : 0 < G.c B
  · obtain ⟨x,bx⟩ := G.somev pos
    obtain ⟨W,s,wx,cw,cr,hole⟩ := G.getBlock l p cl bx
    obtain ⟨D,dom,dc⟩ := can W s cw ⟨x,wx⟩
    obtain ⟨k,ev⟩ := G.ev (G.splitCover cw p.1 p.2.1)
    have whole := G.part W P
    have pay := Nat.mul_le_mul_left r hole
    rw [Nat.mul_one] at pay
    have unit : 2*G.c D + r*G.c (W ∖ₛ P) ≤ G.c (W ∩ₛ P) := by omega
    have rest : G.LocalPay A (B ∖ₛ W) H r := fun U su => can U (fun _ u => (su u).1)
    have sz := G.pos wx; have sz' := G.sumdiff s
    obtain ⟨F,f,fc⟩ := pack l p (B ∖ₛ W) cr rest
    refine ⟨D ∪ₛ F,?_,?_⟩
    · intro y h
      by_cases wy : W y
      · exact G.domL (dom ⟨wy,h.2⟩)
      · exact G.domR (f ⟨⟨h.1,wy⟩,h.2⟩)
    · obtain ⟨m,n⟩ := G.counts P s
      rw [← m,← n,Nat.mul_add]
      have := G.bound D F; omega
  · have n : ∀ x, ¬ B x := fun _ h => pos (G.pos h)
    refine ⟨noneV,fun _ a => False.elim (n _ a.1),?_⟩
    rw [G.nilc,G.zero (A:=B ∖ₛ P) (fun _ a => n _ a.1)]; simp
termination_by G.c B
decreasing_by omega

/-- In doubled units, 2*(ceil(b/2)-1) for b ≥ 2. -/
def save (b : Nat) := b - 2 + b%2

theorem payHigh {A B : S α} {b : Nat} (lo : G.Low A b) (hb : 3 ≤ b) :
    G.LocalPay A B noneV (save b) := by
  intro W _ cw ex
  obtain ⟨D,dom,c⟩ := G.generalOrder (G.lowClosed lo cw) (by omega) ex
  exact ⟨D,fun _ y => dom y.1,by unfold save; omega⟩

/-- A single designated vertex gets the unrounded, rooted order bound. -/
theorem pointedOrder {A : S α} {b : Nat} {x : α} (lo : G.Low A b) (hb : 2 ≤ b) (ax : A x) :
    ∃ D, G.Dom A D ∧ D x ∧ 2*G.c D + b ≤ G.c A + 2 ∧
      (b < G.degree A x → 2*G.c D + b ≤ G.c A + 1) := by
  have inc : one x ⊑ A := by intro y e; rw [show y=x from e]; exact ax
  obtain ⟨D,t,dom,sub,sz,pay⟩ := G.complete lo inc
  have area := G.up (A:=G.nb A x) (B:=A ∩ₛ G.taken (one x))
    (fun _ r => ⟨r.1,x,rfl,Or.inr r.2⟩) (fun r => G.irr x r.2) ⟨ax,G.self rfl⟩
  rw [G.onec] at sz pay
  exact ⟨D,dom,sub rfl,chargeOne _ _ _ _ _ _ hb (lo ax) area pay sz⟩

theorem payment (b k h : Nat) (hb : 3 ≤ b) (hh : k+1 ≤ h) :
    2*k + save b ≤ save b * h := by
  have h1 := Nat.mul_le_mul_left (save b) hh
  rw [Nat.mul_add,Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_right k (show 2 ≤ save b by unfold save; omega)
  omega

end
end DMatch.Graph
