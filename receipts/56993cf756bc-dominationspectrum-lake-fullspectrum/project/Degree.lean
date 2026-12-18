import GBlocks

/-! Domination versus matching in general graphs with no isolated vertices. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- The minimum of all vertex degrees, with value zero on the empty graph. -/
def minDegree : Nat :=
  if h : ∃ x : α, allV x then
    G.degree allV (Classical.choose (minBy allV (G.degree allV) h))
  else 0

theorem minimum (h : ∃ x : α, allV x) :
    G.Low allV G.minDegree ∧ ∃ x, G.degree allV x = G.minDegree := by
  unfold minDegree; rw [dif_pos h]
  have s := Classical.choose_spec (minBy allV (G.degree allV) h)
  exact ⟨fun x a => s.2 x a,_,rfl⟩

theorem remainderLow {K : S α} {d a : Nat} (lo : G.Low allV d)
    (mx : ∀ y, (allV ∖ₛ K) y → G.degree K y ≤ a) : G.Low (allV ∖ₛ K) (d-a) := by
  intro x ax
  have eq : G.degree (allV ∖ₛ K) x + G.degree K x = G.degree allV x := by
    have p : G.nb K x ⊑ G.nb allV x := fun _ h => ⟨trivial,h.2⟩
    have e : G.nb (allV ∖ₛ K) x = G.nb allV x ∖ₛ G.nb K x := by
      funext y; apply propext
      exact ⟨fun h => ⟨⟨trivial,h.2⟩,fun n => h.1.2 n.1⟩,
        fun h => ⟨⟨trivial,fun k => h.2 ⟨k,h.1.2⟩⟩,h.1.2⟩⟩
    unfold degree; rw [e]; exact G.sumdiff p
  have := lo (x:=x) trivial; have := mx x ax; omega

end
end DMatch.Graph
