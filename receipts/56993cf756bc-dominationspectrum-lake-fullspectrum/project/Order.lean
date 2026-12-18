import Five
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- The order bound, uniformly for every nonempty induced vertex set. -/
theorem orderBound {A : S α} {d : Nat} (tf : G.TF) (lo : G.Low A d) (hd : 2 ≤ d) (ne : ∃ x, A x) :
    ∃ D, G.Dom A D ∧ 2 * G.c D + 2*d ≤ G.c A + 4 := by
  by_cases big : ∃ I, I ⊑ A ∧ G.c I = 2 ∧ 2*d + 1 ≤ G.c (A ∩ₛ G.taken I)
  · obtain ⟨I,h,k,l⟩ := big; exact G.many lo hd h k l
  have small : ∀ I, I ⊑ A → G.c I = 2 → G.c (A ∩ₛ G.taken I) ≤ 2*d := by
    intro I i k; exact Nat.le_of_not_gt (fun h => big ⟨I,i,k,h⟩)
  have reg : ∀ t, A t → G.degree A t = d := by
    intro t a
    obtain ⟨u,b,e⟩ := G.near lo a (by omega)
    have p := small (two t u) (by intro z r; rcases r with rfl|rfl <;> assumption) (G.twoc (G.ne e))
    rw [G.coverPair a b e tf] at p
    have := lo a; have := lo b; omega
  obtain ⟨x,ax⟩ := ne
  obtain ⟨y,ay,e⟩ := G.near lo ax (by omega)
  let I := two x y
  let R := A ∖ₛ G.taken I
  have size : G.c I = 2 := G.twoc (G.ne e)
  have sz : G.c A = 2*d + G.c R := by
    have h := G.part A (G.taken (two x y))
    rw [G.coverPair ax ay e tf, reg _ ax, reg _ ay] at h
    unfold R I; omega
  have rich := G.rich lo small
  have sub : R ⊑ A := fun _ r => r.1
  have dom : G.Dom (A ∖ₛ R) I := fun _ a => Classical.byContradiction (fun n => a.2 ⟨a.1,n⟩)
  by_cases ev : G.c R % 2 = 0
  · obtain ⟨F,f,c⟩ := G.double rich R sub
    refine ⟨I ∪ₛ F,?_,by have := G.bound I F; omega⟩
    intro t at'; by_cases r : R t
    · exact G.domR (f r)
    · exact G.domL (dom ⟨at',r⟩)
  by_cases many : 5 ≤ G.c R
  · obtain ⟨z,p⟩ := G.largeTriple lo hd ax ay (G.ne e) (Nat.le_of_eq sz) many
    obtain ⟨D,g,c⟩ := G.ext3 rich sub dom p
    exact ⟨D,g,by omega⟩
  · exact G.smallOdd tf rich ax ay e reg (by omega) (show 0 < G.c R from by omega)

end
end DMatch.Graph
