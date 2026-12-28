import CyclicBlock

/-! Pairing two deficient vertices in each of two circulant blocks. -/

namespace Prizmic.Construct

def link (p q x y : ℕ) := if (x=0 ∧ y=0) ∨ (x=p ∧ y=q) then 1 else 0

theorem link_symm (p q x y : ℕ) : link p q x y = link q p y x := by
  unfold link; split_ifs <;> omega

theorem link_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (x : ℕ) :
    rowSum (2*q) (link p q x) = deficient p x := by
  by_cases h : x=0
  · rw [row_congr (g:=fun y => if y=0 then 1 else 0)
      (by intro y hy; dsimp only; unfold link; split_ifs <;> omega),row_single]
    unfold deficient; split_ifs <;> omega
  by_cases h' : x=p
  · rw [row_congr (g:=fun y => if y=q then 1 else 0)
      (by intro y hy; dsimp only; unfold link; split_ifs <;> omega),row_single]
    unfold deficient; split_ifs <;> omega
  · rw [row_congr (g:=fun _ => 0)
      (by intro y hy; dsimp only; unfold link; split <;> omega),row_zero]
    unfold deficient; split <;> omega

structure Shape where
  h : ℕ
  p : ℕ
  q : ℕ
  pos : 0 < h
  left : h < p
  right : h+1 < q

namespace Shape
variable (T : Shape)

def order := 2*T.p+2*T.q

def adj (x y : ℕ) :=
  if x < 2*T.p then
    if y < 2*T.p then cyclic T.p T.h x y else link T.p T.q x (y-2*T.p)
  else
    if y < 2*T.p then link T.q T.p (x-2*T.p) y
    else cyclic T.q (T.h+1) (x-2*T.p) (y-2*T.p)

def graph := encode T.order T.adj

theorem symm (x y : ℕ) : T.adj x y = T.adj y x := by
  unfold adj
  by_cases hx : x < 2*T.p <;> by_cases hy : y < 2*T.p <;>
    simp only [if_pos,hx,hy] <;> first | exact cyclic_symm .. | exact link_symm ..

theorem diagonal (x : ℕ) : T.adj x x = 0 := by
  unfold adj
  by_cases hx : x < 2*T.p
  · simp [hx,cyclic_diag T.left]
  · simp [hx,cyclic_diag T.right]

theorem bit {x y : ℕ} (hx : x < T.order) (hy : y < T.order) : T.adj x y ≤ 1 := by
  unfold adj
  unfold order at hx hy
  split
  · split
    · exact cyclic_bit T.left (by omega) (by omega)
    · unfold link; split <;> omega
  · split
    · unfold link; split <;> omega
    · exact cyclic_bit T.right (by omega) (by omega)

theorem degree_formula {x : ℕ} (hx : x < T.order) :
    degree T.graph x = if x < 2*T.p then 2*T.h+1 else 2*T.h+3 := by
  have hp : 0 < T.p := Nat.lt_trans T.pos T.left
  have hq : 0 < T.q := Nat.lt_trans (Nat.succ_pos _) T.right
  unfold graph
  rw [degree_encode hx (T.diagonal x) (fun y _ => T.symm x y) (fun _ => T.bit hx)]
  unfold order at hx ⊢
  rw [row_split]
  split
  · next h =>
    have h₁ : rowSum (2*T.p) (T.adj x) = rowSum (2*T.p) (cyclic T.p T.h x) := by
      apply row_congr
      intro y hy
      simp [adj,h,hy]
    have h₂ : rowSum (2*T.q) (fun i => T.adj x (2*T.p+i)) =
        rowSum (2*T.q) (link T.p T.q x) := by
      apply row_congr
      intro y hy
      simp [adj,h]
    rw [h₁,h₂,link_sum hp hq]
    exact cyclic_sum T.left h
  · next h =>
    have h₁ : rowSum (2*T.p) (T.adj x) = rowSum (2*T.p) (link T.q T.p (x-2*T.p)) := by
      apply row_congr
      intro y hy
      simp [adj,h,hy]
    have h₂ : rowSum (2*T.q) (fun i => T.adj x (2*T.p+i)) =
        rowSum (2*T.q) (cyclic T.q (T.h+1) (x-2*T.p)) := by
      apply row_congr
      intro y hy
      simp [adj,h]
    rw [h₁,h₂,link_sum hq hp,Nat.add_comm,cyclic_sum T.right (by omega)]
    omega

theorem conn : Connected T.order T.graph := by
  have hp : 0 < T.p := Nat.lt_trans T.pos T.left
  have hq : 0 < T.q := Nat.lt_trans (Nat.succ_pos _) T.right
  have go : ∀ x < T.order, Walk T.graph 0 x := by
    intro x
    induction x with
    | zero => exact fun _ => Walk.refl _
    | succ x ih =>
      intro hx
      by_cases h : x+1=2*T.p
      · apply Walk.edge
        apply encode_mem.mpr
        refine ⟨by omega,hx,?_⟩
        have hp' : 0 < 2*T.p := by omega
        simp [adj,h,hp',link]
      · apply Walk.join (ih (by omega))
        apply Walk.edge
        apply encode_mem.mpr
        refine ⟨by omega,hx,?_⟩
        by_cases hl : x+1 < 2*T.p
        · simp only [adj,if_pos (by omega : x < 2*T.p),if_pos hl]
          exact cyclic_next T.left T.pos hl
        · simp only [adj,if_neg (by omega : ¬x < 2*T.p),if_neg hl]
          rw [show x+1-2*T.p=x-2*T.p+1 by omega]
          unfold order at hx
          exact cyclic_next T.right (by omega) (by omega)
  exact fun i hi j hj => Walk.join (Walk.rev (go i hi)) (go j hj)

end Shape
end Prizmic.Construct

#print axioms Prizmic.Construct.Shape.conn
#print axioms Prizmic.Construct.Shape.degree_formula

