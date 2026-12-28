import Thresholds

/-! The exact index of a three-class graph. The two threshold cuts
count the low-to-middle and middle-to-high edges respectively, with
a low-to-high edge counted once in each. The correction is strictly
positive for the two small central degrees. -/

noncomputable section
namespace Prizmic.Small

def Three (n R : ℕ) (E : Edges) :=
  ∀ v < n, degree E v=R-1 ∨ degree E v=R ∨ degree E v=R+1

def atLeast (n : ℕ) (E : Edges) (d : ℕ) :=
  (List.range n).filter fun v => decide (d ≤ degree E v)

def cutSize (n : ℕ) (E : Edges) (d : ℕ) := boundary (atLeast n E d) E

def correction (R : ℕ) : ℝ := g (R-1) (R+1) - g (R-1) R - g R (R+1)

theorem correction_pos {R : ℕ} (hr : R=6 ∨ R=8) : 0 < correction R := by
  rcases hr with rfl|rfl
  · change 0 < g 5 7 - g 5 6 - g 6 7
    linarith only [A_better,B_better,g_strict (show 5 < 6 by decide),
      g_strict (show 6 < 7 by decide)]
  · change 0 < g 7 9 - g 7 8 - g 8 9
    linarith only [C_better,g_strict (show 8 < 9 by decide)]

private theorem price_identity {R x y : ℕ} (hr : 2 ≤ R)
    (hx : x=R-1 ∨ x=R ∨ x=R+1) (hy : y=R-1 ∨ y=R ∨ y=R+1) :
    weight x y = 1 / Real.sqrt 2 +
      ((if R ≤ x ↔ R ≤ y then 0 else 1 : ℕ):ℝ)*g (R-1) R +
      ((if R+1 ≤ x ↔ R+1 ≤ y then 0 else 1 : ℕ):ℝ)*g R (R+1) +
      (straddles R x y:ℝ)*correction R := by
  have h₀ : 0 < R-1 := by omega
  have h₁ : 0 < R := by omega
  have h₂ : 0 < R+1 := by omega
  have ha : ¬R ≤ R-1 := by omega
  have hb : ¬R+1 ≤ R-1 := by omega
  have hc : R-1 < R := by omega
  have hd : ¬R < R-1 := by omega
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x <;> subst y <;>
    simp [straddles,ha,hb,hc,hd,weight_diag _ h₀,weight_diag _ h₁,weight_diag _ h₂,
      correction,g,weight_symm R (R-1),weight_symm (R+1) R,weight_symm (R+1) (R-1)]

theorem three_index {n m R : ℕ} {E : Edges} (hr : 2 ≤ R) (hv : Valid n m E)
    (ht : Three n R E) :
    dso E = alternative m R (cutSize n E R) (cutSize n E (R+1)) +
      (spans R E:ℝ)*correction R := by
  have h : ∀ es : Edges, (∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) →
      (es.map fun p => weight (degree E p.1) (degree E p.2)).sum =
      (es.length:ℝ)/Real.sqrt 2 +
      (boundary (atLeast n E R) es:ℝ)*g (R-1) R +
      (boundary (atLeast n E (R+1)) es:ℝ)*g R (R+1) +
      ((es.map fun p => straddles R (degree E p.1) (degree E p.2)).sum:ℝ)*correction R := by
    intro es
    induction es with
    | nil => simp [boundary]
    | cons p es ih =>
      intro he
      obtain ⟨x,y⟩ := p
      obtain ⟨hxy,hy⟩ : x < y ∧ y < n := he (x,y) (by simp)
      have hx := Nat.lt_trans hxy hy
      specialize ih (fun _ hm => he _ (by simp [hm]))
      have hm : ∀ d v, v < n → (v ∈ atLeast n E d ↔ d ≤ degree E v) :=
        fun d v h => by simp [atLeast,h]
      simp only [List.map_cons,List.sum_cons,List.length_cons,boundary,
        hm _ _ hx,hm _ _ hy,Nat.cast_add,Nat.cast_one]
      rw [price_identity hr (ht x hx) (ht y hy),ih,add_div]
      ring
  specialize h E hv.2.2.1
  rw [hv.1] at h
  simp only [dso,alternative,cutSize,spans,ends,List.map_map,Function.comp_def]
  exact h

def Profile (s : Spec) (E : Edges) : Prop :=
  Three s.n s.R E ∧
    (degreeClass s.n (s.R-1) E).length = s.L ∧
    (degreeClass s.n s.R E).length = s.M ∧
    (degreeClass s.n (s.R+1) E).length = s.H ∧
    cutSize s.n E s.R = s.a ∧ cutSize s.n E (s.R+1) = s.b ∧ spans s.R E = 0

theorem profile_value {s : Spec} {E : Edges} (hr : 2 ≤ s.R) (hv : Valid s.n s.m E)
    (ht : Profile s E) : dso E = alternative s.m s.R s.a s.b := by
  obtain ⟨h₁,_,_,_,ha,hb,hs⟩ := ht
  rw [three_index hr hv h₁,ha,hb,hs,Nat.cast_zero,zero_mul,add_zero]

end Prizmic.Small
end

#print axioms Prizmic.Small.three_index

