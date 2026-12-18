import Dom

/-! The order bound for arbitrary nonempty induced sets.
The only obstruction to rounding the charge for a single chosen vertex
would be a regular graph with both odd degree and odd order. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def rows : List α → (α → Nat) → Nat
| [], _ => 0
| x :: l, f => f x + rows l f

/-- Counting an irreflexive symmetric relation on a list counts each pair twice. -/
theorem rowsEven (R : α → α → Prop) (symm : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (L : List α) :
    ∃ k, rows L (fun x => num L (R x)) = 2*k := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons y l ih =>
    obtain ⟨k,ek⟩ := ih
    have addCol : ∀ T : List α,
        rows T (fun x => num (y::l) (R x)) = num T (R y) + rows T (fun x => num l (R x)) := by
      intro T
      induction T with
      | nil => rfl
      | cons x t it =>
        have xy : R x y ↔ R y x := ⟨symm x y,symm y x⟩
        simp only [rows,num,xy] at it ⊢
        omega
    refine ⟨k + num l (R y),?_⟩
    rw [rows,addCol,ek,num,if_neg (irr y)]
    omega

/-- Handshaking, restricted to the induced set A. -/
theorem regularEven {A : S α} {d : Nat} (reg : ∀ x, A x → G.degree A x = d) :
    G.c A * d % 2 = 0 := by
  let R := fun x y => A x ∧ A y ∧ G.E x y
  obtain ⟨k,hk⟩ := rowsEven R (fun _ _ r => ⟨r.2.1,r.1,G.sym r.2.2⟩)
    (fun x r => G.irr x r.2.2) G.vs
  have count : (fun x => num G.vs (R x)) = (fun x => if A x then d else 0) := by
    funext x
    change G.c (R x) = _
    by_cases ax : A x
    · rw [if_pos ax, ← reg x ax]
      exact G.exte (fun _ => ⟨fun r => r.2,fun r => ⟨ax,r⟩⟩)
    · rw [if_neg ax]; exact G.zero (fun _ r => ax r.1)
  have weight : ∀ L : List α, rows L (fun x => if A x then d else 0) = num L A * d := by
    intro L
    induction L with
    | nil => simp [rows,num]
    | cons x l ih => rw [rows,num,ih,Nat.add_mul]; by_cases ax : A x <;> simp [ax]
  rw [count,weight] at hk
  unfold c; omega

/-- Singleton completion: if the degree p is strictly higher than d, the charge
is strictly better. The last inequality uses d ≥ 2 when t ≥ 2. -/
theorem chargeOne (p d t s n z : Nat) (hd : 2 ≤ d) (hp : d ≤ p)
    (area : p + 1 ≤ s) (pay : t*d + 1 ≤ s) (size : 2*z + s ≤ 2*1 + n + t) :
    2*z + d ≤ n + 2 ∧ (d < p → 2*z + d ≤ n + 1) := by
  by_cases small : t ≤ 1
  · omega
  have h := Nat.mul_le_mul_left (t-1) hd
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at h
  omega

theorem generalOrder {A : S α} {d : Nat} (lo : G.Low A d) (hd : 2 ≤ d) (ne : ∃ x, A x) :
    ∃ D, G.Dom A D ∧ 2*G.c D + d ≤ 2*(G.c A / 2) + 2 := by
  obtain ⟨v,av,mx⟩ := maxBy A (G.degree A) ne (G.c A) (fun _ _ => G.mono (fun _ h => h.1))
  have inc : one v ⊑ A := by intro y e; rw [show y=v from e]; exact av
  obtain ⟨D,t,dom,_,sz,pay⟩ := G.complete lo inc
  have area := G.up (A:=G.nb A v) (B:=A ∩ₛ G.taken (one v))
    (fun _ r => ⟨r.1,v,rfl,Or.inr r.2⟩) (fun r => G.irr v r.2) ⟨av,G.self rfl⟩
  rw [G.onec] at sz pay
  obtain ⟨base,strict⟩ := chargeOne _ _ _ _ _ _ hd (lo av) area pay sz
  refine ⟨D,dom,?_⟩
  by_cases big : d < G.degree A v
  · have := strict big; omega
  have reg : ∀ x, A x → G.degree A x = d := by
    intro x ax; have := mx x ax; have := lo ax; omega
  have even := G.regularEven reg
  rw [Nat.mul_mod] at even
  by_cases ae : G.c A % 2 = 0
  · omega
  rw [show G.c A % 2 = 1 from by omega, Nat.one_mul, Nat.mod_mod] at even
  omega

end
end DMatch.Graph
