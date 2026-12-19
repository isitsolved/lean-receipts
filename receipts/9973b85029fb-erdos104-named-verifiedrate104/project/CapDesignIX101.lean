import CapWindowIX101

/- The only rank input needed from VIII, stripped of all valuation
scaling and matrix denominator hypotheses. -/
namespace CapWindowIX101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F ω α ι : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {V : List α} {E : List (Quad α)} {X : α → XYZ → F} {σ : α → F}
  {P : F → Prop} {J B T L H : Nat} {z : F}

structure Design (d : Divisors v) (V : List α) (E : List (Quad α)) (A : α → ι → F)
    (P : F → Prop) (J T : Nat) : Prop where
  nv : V.Nodup
  ne : E.Nodup
  properE : ∀ e ∈ E, proper e
  vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V
  pairs : UniquePairs E
  degree : Degree V E J
  nz : ∀ i ∈ V, ∃ f, A i f ≠ 0
  rows : ∀ e ∈ E, ∀ a b c, inner e a c → inner e b c → a ≠ b →
    ∃ r t : F, r ≠ 0 ∧ t ≠ 0 ∧ (∀ f, A b f=r*A a f+t*A c f) ∧
      ∃ m ≤ 2*T, Cut d P (Common P r t) m

def evals (X : α → XYZ → F) (E : List (Quad α)) (σ : α → F) (i : α) (f : α → F) : F :=
  if Solution X E σ f then f i else 0

theorem eval_nonzero (g : GeometryGraph V E X) (hn : ∀ i, σ i ≠ 0)
    {i : α} (hi : i ∈ V) : ∃ f, evals X E σ i f ≠ 0 := by
  obtain ⟨j,hj⟩ := g.points.nz i hi
  let f := fun a => X a j/σ a
  have hf : Solution X E σ f := by
    intro e _ a b c _ _ r t hr
    have := hn a; have := hn b; have := hn c; have := hr j
    unfold f
    grind
  refine ⟨f,?_⟩
  rw [evals,if_pos hf]
  have := hn i
  unfold f
  grind

theorem window_design {n : Nat} (hp : Window d n H P)
    (g : GeometryGraph V E X) (col : CollinearRows X E)
    (nv : V.Nodup) (nd : E.Nodup) (uq : UniquePairs E) (deg : Degree V E J)
    (hn : ∀ i, σ i ≠ 0) (sm : SmallGains d X E σ T) :
    Design d V E (evals X E σ) P J T := by
  refine ⟨nv,nd,g.properE,g.vertices,uq,deg,fun _ hi => eval_nonzero g hn hi,?_⟩
  intro e he a b c hac hbc hab
  obtain ⟨r,t,hrel⟩ := collinear_span g col he hac (inner_attends hbc).1
  obtain ⟨_,_,_,hr,ht,hsol⟩ := normalized_row d g hn sm he hac hbc hab hrel
  have h₁ := g.gain he hbc hrel
  have hba := inner_of_attends (inner_attends hbc).1 (inner_attends hac).1 hab.symm
  have h₂ := g.gain (a:=c) (r:=t) (t:=r) he hba (by intro i; rw [hrel]; grind)
  have := hn a; have := hn b; have := hn c
  refine ⟨r*σ a/σ b,t*σ c/σ b,by grind,by grind,?_,_,by omega, hp.common _ _⟩
  intro f
  unfold evals
  by_cases hf : Solution X E σ f
  · simpa only [if_pos hf] using hsol f hf
  · simp only [if_neg hf]; grind

def Represented (P : F → Prop) (A : α → ι → F) (s : List Nat)
    (ζ : Nat → ι → F) (i : α) :=
  ∃ x : F, x≠0 ∧ P x ∧ ∃ p : Nat → F, (∀ j ∈ s, P (p j)) ∧
    ∀ f, x*A i f=fs s (fun j => ζ j f * p j)

/-- The pure subspace statement. There are no height estimates here:
d only determines the field of allowed constants. L is the required
ratio between the dimension of P and the loss T. -/
def SubspaceRank (d : Divisors v) (α : Type) (J B L : Nat) :=
  ∀ (ι : Type) (V : List α) E (A : α → ι → F) (P : F → Prop) (T : Nat),
    Linear d P → (∃ s : List F, (∀ y ∈ s, P y) ∧ ∀ x, P x → Span d s x) →
    (∃ u : List F, L*(1+T) ≤ u.length ∧ (∀ x ∈ u, P x) ∧ Independent d u) →
    Design d V E A P J T →
    ∃ W : List α, ∃ s : List Nat, ∃ ζ : Nat → ι → F,
      4*J*W.length ≤ V.length ∧ s.length ≤ B ∧
      ∀ i ∈ V, i ∉ W → Represented P A s ζ i

theorem represent_cover (d : Divisors v) (low : ∀ x, P x → sizeH d x ≤ H)
    {i : α} {s : List Nat} {ζ : Nat → (α → F) → F}
    (h : Represented P (evals X E σ) s ζ i) :
    Covered d X E σ s ζ (2*H) i := by
  obtain ⟨x,hx,hp,p,hp',hr⟩ := h
  refine ⟨fun j => p j/x,?_,?_⟩
  · intro j hj
    apply Nat.le_trans (sizeH_solve d hx (Field.div_mul_cancel hx))
    have := low _ hp; have := low _ (hp' _ hj)
    omega
  · intro f hf
    have hrel := hr f
    rw [evals,if_pos hf] at hrel
    have he : x * fs s (fun j => ζ j f * (p j/x)) = fs s (fun j => ζ j f * p j) := by
      rw [←fs_mul]
      exact fs_congr (fun _ _ => by grind)
    grind

theorem rank_anchor (res : ConstantResidue d) (hz : 0<sizeH d z)
    (rank : SubspaceRank d α J B L) :
    AnchorIX d α J B (2*L*sizeH d z) := by
  intro X V E g col nv nd uq deg σ hn T sm
  have win := pole_window res hz (L*(1+T))
  obtain ⟨s₀,_,hm,hs⟩ := win.finite
  obtain ⟨u,hu,hm',ind⟩ := win.large
  obtain ⟨W,s,ζ,hw,hlen,covered⟩ := rank (α → F) V E (evals X E σ) _ T
    win.linear ⟨s₀,hm,hs⟩ ⟨u,by omega,hm',ind⟩ (window_design win g col nv nd uq deg hn sm)
  refine ⟨W,s,ζ,hw,hlen,?_⟩
  intro i hi hnot
  rw [show 2*L*sizeH d z*(1+T)=2*(L*(1+T)*sizeH d z) by grind]
  exact represent_cover d win.height (covered i hi hnot)

theorem rank_basis (res : ConstantResidue d) (hz : 0<sizeH d z)
    (rank : SubspaceRank d α J B L) :
    BasisIX d α J B (anchorCost B (2*L*sizeH d z)) :=
  anchor_basis d (rank_anchor res hz rank)

end
end CapWindowIX101
#print axioms CapWindowIX101.window_design
#print axioms CapWindowIX101.represent_cover
#print axioms CapWindowIX101.rank_anchor
#print axioms CapWindowIX101.rank_basis
