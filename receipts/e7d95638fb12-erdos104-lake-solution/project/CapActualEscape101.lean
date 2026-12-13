import CapActualMixed101
import CapEscape101
import CapAtlasChosen101
import CapGaugedRows101

namespace CapActualEscape101
open Filter CapAD101 CapVal101 CapAnchorForms101 CapProtect101
open CapBits101 CapRef101 CapChosen101 CapQuad101 CapGaugedRows101
open CapCluster101 CapEntry101 CapEscape101
noncomputable section
set_option autoImplicit false
variable {ν : Code} {L M : Ref → Prop} {d q K D : ℕ}
    {F W Z : Type} [Field F] [AddCommGroup W] [Module F W] [Field Z]
    {X : Ref → W} {Y : Ref → XYZ → Z}
theorem nonzero (H : Sample ν L M d q K) (sep : separate F L X)
    (a : Ref) (ha : ID L a) : X a ≠ 0 := by
  obtain ⟨p,hp⟩ := H.nonempty
  have ab : (E ν p).a ≠ (E ν p).b :=
    (CapBall101.convert_distinct (proper_edge H.core.lim (H.core.mark p hp))).1
  by_cases h : a=(E ν p).a
  · simpa using sep a ha _ (cornerID H.core hp .B) (h ▸ ab) 0
  simpa using sep a ha _ (cornerID H.core hp .A) h 0

theorem rows (H : Sample ν L M d q K) (sep : separate F L X) (hp : pairs F ν M X)
    (D : ℕ) : Rows (B ν L d D) (quads ν L M d D) X F := by
  refine ⟨fun a ha => nonzero H sep a (B_mem H.core.lim ha),
    fun a ha b hb => sep a (B_mem H.core.lim ha) b (B_mem H.core.lim hb),?_⟩
  intro e he
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp he
  exact hp p (T_mem H.core hm)

theorem B_large (H : Sample ν L M d q K) (N : ℕ) :
    ∀ᶠ D : ℕ in atTop, N ≤ (B ν L d D).length := by
  filter_upwards [lower H,eventually_ge_atTop (c d q*N+1)] with D hl hd
  have h : N < (A ν L D).length := Nat.lt_of_mul_lt_mul_left (show c d q*N < _ from hd.trans hl)
  exact h.le.trans (length_sub A_nodup (fun _ h => CapChosen101.subset H.core.lim h))

theorem radius_bound (H : Sample ν L M d q K) (hd : d≤D) {h n : ℕ}
    (hb : K^2 * (h+1)*n < (B ν L d D).length^2) : h*n < D^2 := by
  have hh := hb.trans_le (Nat.pow_le_pow_left (H.upper D hd) 2)
  rw [mul_pow,Nat.mul_assoc] at hh
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.lt_of_mul_lt_mul_left hh)
variable [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]

/-- Absolute uniformity: once a component and an accuracy are fixed, a
single threshold handles every proper subspace at every larger radius. -/
theorem quiet (aff : PhysicalAffine ℝ Ref) (H : Sample ν L M d q K)
    (real : CapAtlasChosen101.Supported ν L M d Y)
    (sep : separate F L X) (hp : pairs F ν M X) :
    Quiet ν L M d (fun _ χ => ∃ U : Submodule F W, U≠⊤ ∧ χ=(fun a => X a∈U)) := by
  intro h
  have hk := H.pos
  obtain ⟨N,_,bound⟩ := actual_subspace aff (J:=K^2*(h+1)) (by positivity)
  filter_upwards [eventually_ge_atTop d,B_large H N] with D hd hn χ hx
  obtain ⟨U,_,rfl⟩ := hx
  obtain ⟨Y₀,r,t,_⟩ := (real D).2.2 0
  exact radius_bound H hd (bound hn r t (rows H sep hp D) U)

theorem escape (aff : PhysicalAffine ℝ Ref) (H : Sample ν L M d q K)
    (real : CapAtlasChosen101.Supported ν L M d Y)
    (sep : separate F L X) (hp : pairs F ν M X)
    (hspan : Submodule.span F (X '' IDs L)=⊤) (g : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ U : Submodule F W, U≠⊤ →
      g*pop (A ν L D) (fun a => X a∈U) < (A ν L D).length :=
  actual_subspaces H (CapGaugedRows101.supported H.core hp) hspan (quiet aff H real sep hp) g

theorem span (aff : PhysicalAffine ℝ Ref) (H : Sample ν L M d q K)
    (real : CapAtlasChosen101.Supported ν L M d Y)
    (sep : separate F L X) (hp : pairs F ν M X)
    (hspan : Submodule.span F (X '' IDs L)=⊤) (g : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ s : List Ref, s.Nodup → s⊆A ν L D →
      (A ν L D).length≤g*s.length → Submodule.span F (X '' {a | a∈s})=⊤ :=
  actual_span H (CapGaugedRows101.supported H.core hp) hspan (quiet aff H real sep hp) g
end
end CapActualEscape101
#print axioms CapActualEscape101.rows
#print axioms CapActualEscape101.quiet
#print axioms CapActualEscape101.escape
#print axioms CapActualEscape101.span
