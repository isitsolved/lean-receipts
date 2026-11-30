import RealCubeGeometry

namespace RealCube
noncomputable section

theorem vertices_card (d : ℕ) {h : ℝ} (hp : 0 < h) (a : Point d) :
    (vertices d h a).card = 2^d := by
  induction d with
  | zero => simp [vertices]
  | succ d ih =>
    have sep : a.1 ≠ a.1+h := by linarith
    change (({a.1, a.1+h} : Finset ℝ) ×ˢ vertices d h a.2).card = _
    rw [Finset.card_product, Finset.card_pair sep, ih, pow_succ, Nat.mul_comm]

private theorem endpoints_unique {a b h k x y : ℝ} (hh : 0<h) (hk : 0<k) (hne : h≠k)
    (hx : x=a ∨ x=a+h) (hx' : x=b ∨ x=b+k)
    (hy : y=a ∨ y=a+h) (hy' : y=b ∨ y=b+k) : x=y := by
  rcases hx with h₁|h₁ <;> rcases hx' with h₂|h₂ <;> rcases hy with h₃|h₃ <;>
    rcases hy' with h₄|h₄ <;> first | linarith | exact False.elim (hne (by linarith))

/-- In real coordinates, distinct positive side lengths permit one common vertex at most. -/
theorem unequal_inter_card (d : ℕ) {h k : ℝ} (hh : 0<h) (hk : 0<k) (hne : h ≠ k)
    (a b : Point d) : ((vertices d h a) ∩ (vertices d k b)).card ≤ 1 := by
  induction d with
  | zero => exact Finset.card_le_one.mpr (fun x _ y _ => @Subsingleton.elim Unit _ x y)
  | succ d ih =>
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xa,xb⟩ := Finset.mem_inter.mp hx
    obtain ⟨ya,yb⟩ := Finset.mem_inter.mp hy
    obtain ⟨xf,xt⟩ := Finset.mem_product.mp xa
    obtain ⟨xf',xt'⟩ := Finset.mem_product.mp xb
    obtain ⟨yf,yt⟩ := Finset.mem_product.mp ya
    obtain ⟨yf',yt'⟩ := Finset.mem_product.mp yb
    apply Prod.ext
    · simp only [Finset.mem_insert,Finset.mem_singleton] at xf xf' yf yf'
      exact endpoints_unique hh hk hne xf xf' yf yf'
    · have sub := Finset.card_le_one.mp (ih a.2 b.2)
      exact sub x.2 (Finset.mem_inter.mpr ⟨xt,xt'⟩) y.2 (Finset.mem_inter.mpr ⟨yt,yt'⟩)

end
end RealCube
