import CapTrimGauge101
/-!
# Bounded contrasts at a finite set of exceptional places

The large-place unit and finite-place contrast conditions are combined
only after constructing one ordinary field-valued gauge. Potentials need
not arise from a single field norm or be compatible between places.
-/
namespace CapShortGauge101
open Classical CapAD101 CapLattice101 Filter
open CapVal101 (attends UniquePairs Degree Walk Place)
noncomputable section
variable {F α ι Ω:Type} [Field F]
  {V S : List α} {a b c : α} {X : α → ι → F}
  {E G Z : List (Quad α)} {e f : Quad α} {m k D p₁ l J N : ℕ}
  {φ:F→ℝ} {ψ:Ω→F→ℝ} {s:α→ℝ} {r t:F} {C B:ℝ} {σ:α→F}
  {P:ℕ→Place F→Prop}

/-- No convention at zero is needed. -/
def LogAdd (φ:F→ℝ) :=
  ∀x y:F,x≠0 → y≠0 → φ (x*y)=φ x+φ y

def EdgeBound (X:α→ι→F) (φ:F→ℝ) (s:α→ℝ) (C:ℝ) (e:Quad α) :=
  ∀a b c,CapVal101.inner e a c → CapVal101.inner e b c →
    ∀r t:F,(∀i,X b i=r*X a i+t*X c i) → |φ r+s a-s b|≤C

def Bounded (P:ℕ→Place F→Prop) (p₁:ℕ) (ψ:Ω→F→ℝ) (C:ℝ) : Set F :=
  {r:F | r≠0 ∧ (∀l≥p₁,∀v,P l v → v.ord r=0) ∧ ∀i,|ψ i r|≤C}

structure Northcott (P:ℕ→Place F→Prop) (p₁:ℕ) (ψ:Ω→F→ℝ) : Prop where
  add : ∀i,LogAdd (ψ i)
  finite : ∀C:ℝ,(Bounded P p₁ ψ C).Finite

/-- A fixed finite list is not required in the input; its existence
follows from the scalar boundedness hypothesis. -/
def Coefficients (X:α→ι→F) (E:List (Quad α)) (σ:α→F) (U:Set F) :=
  ∀e∈E,∀a b c,CapVal101.inner e a c → CapVal101.inner e b c →
    ∀r t:F,(∀i,X b i=r*X a i+t*X c i) → r*σ a/σ b ∈ U


theorem LogAdd.one (h:LogAdd φ) : φ 1=0 := by
  have hh := h _ _ one_ne_zero one_ne_zero
  rw [one_mul] at hh
  linarith

theorem walk_cost (h:LogAdd φ) (g:GeometryGraph V E X)
    (hb:∀e∈E,EdgeBound X φ s C e) (hw:Walk X E a b r Z) :
    |φ r+s a-s b|≤(Z.length:ℝ)*C := by
  induction hw with
  | nil => simp [h.one]
  | @cons a b c d r t z e Z he hac hbc heq wt ih =>
    have harc := hb _ he _ _ _ hac hbc _ _ heq
    rw [h _ _ (g.gain he hbc heq) (g.reverse wt).1,
      show φ r+φ z+s a-s d=(φ r+s a-s b)+(φ z+s b-s d) by ring,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,add_comm (_*C)]
    exact (abs_add_le _ _).trans (add_le_add harc ih)

theorem ShortGauge.bounded [Fintype ι] [DecidableEq ι]
    (sq:ShortGauge X E σ N) (g:GeometryGraph V E X)
    (hl:LargePlaces P p₁ X E) (hs:Northcott P p₁ ψ) (hc:0≤C)
    (hb:∀i,∃s:α→ℝ,∀e∈E,EdgeBound X (ψ i) s C e) :
    Coefficients X E σ (Bounded P p₁ ψ (N*C)) := by
  intro e he a b c hac hbc r t heq
  obtain ⟨u,Z,hw,hz⟩ := sq.closed _ he _ _ _ hac hbc r t heq
  refine ⟨(g.reverse hw).1,fun _ h v hv => (hl.cycles h hv hw).2,?_⟩
  intro i
  obtain ⟨s,hb'⟩ := hb i
  have hh := walk_cost (hs.add i) g hb' hw
  rw [add_sub_cancel_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) hc)

/-- Separate small-contrast statements: no uniformity in the exceptional
place, nor simultaneous choice of the potentials, is assumed here. -/
def SparseCosts (X:α→ι→F) (U:ℕ→List (Quad α)) (φ:F→ℝ) :=
  ∀n:ℕ,∃C:ℝ,∀ᶠD:ℕ in atTop,∃s:α→ℝ,
    n*pop (U D) (fun e => ¬EdgeBound X φ s C e) ≤ D^2

variable {U:ℕ→List (Quad α)}

theorem EdgeBound.mono (he:EdgeBound X φ s C e) (hc:C≤B) : EdgeBound X φ s B e :=
  fun a b c h₁ h₂ r t h => (he a b c h₁ h₂ r t h).trans hc

theorem pop_or {β:Type} (U:List β) (P Q:β→Prop) :
    pop U (fun e => P e ∨ Q e) ≤ pop U P + pop U Q := by
  unfold pop
  rw [←mass_add]
  apply mass_mono
  intro e _
  by_cases hp:P e <;> by_cases hq:Q e <;> simp [tick,hp,hq]

theorem combine_finset (h:∀i,SparseCosts X U (ψ i)) (S:Finset Ω) (n:ℕ) :
    ∃C:ℝ,0≤C ∧ ∀ᶠ D:ℕ in atTop,∃bad:Quad α→Prop,n*pop (U D) bad ≤ D^2 ∧
      ∀i∈S,∃s:α→ℝ,∀e,¬bad e → EdgeBound X (ψ i) s C e := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨0,le_rfl,Eventually.of_forall fun D => ⟨fun _ => False,?_,?_⟩⟩
    · simp [CapVal101.pop_filter]
    · simp
  | @insert i S _ ih =>
    obtain ⟨C,hc,hc'⟩ := ih (2*n)
    obtain ⟨B,hb⟩ := h i (2*n)
    refine ⟨max C B,hc.trans (le_max_left _ _),?_⟩
    filter_upwards [hc',hb] with D h₁ h₂
    obtain ⟨bad,hbad,hOK⟩ := h₁
    obtain ⟨s,hs⟩ := h₂
    let bad' := fun e => ¬EdgeBound X (ψ i) s B e
    refine ⟨fun e => bad e ∨ bad' e,?_,?_⟩
    · have hu := Nat.mul_le_mul_left n (pop_or (U D) bad bad')
      rw [Nat.mul_add] at hu
      rw [Nat.mul_assoc] at hbad
      change 2*n*pop (U D) bad' ≤ D^2 at hs
      rw [Nat.mul_assoc] at hs
      omega
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨s,fun e he => EdgeBound.mono
        (Classical.byContradiction fun hh => he (.inr hh)) (le_max_right _ _)⟩
    obtain ⟨u,hu⟩ := hOK j hj
    exact ⟨u,fun e he => (hu _ (fun hh => he (.inl hh))).mono (le_max_left _ _)⟩

theorem combine_costs [Finite Ω] (h:∀i,SparseCosts X U (ψ i)) (n:ℕ) :
    ∃C:ℝ,0≤C ∧ ∀ᶠ D:ℕ in atTop,∃bad:Quad α→Prop,n*pop (U D) bad ≤ D^2 ∧
      ∀i,∃s:α→ℝ,∀e,¬bad e → EdgeBound X (ψ i) s C e := by
  let := Fintype.ofFinite Ω
  simpa using combine_finset h Finset.univ n

/-- One finite set works at arbitrarily large radii; neither the selected
sublists nor their vertex gauges depend on the place or embedding. -/
theorem finite_coefficients [Fintype ι] [DecidableEq ι] [Finite Ω]
    {W:ℕ→List α} {b:ℕ} (hb:0<b) (hn:Northcott P p₁ ψ)
    (h:∀i,SparseCosts X U (ψ i))
    (many:∃ᶠ D:ℕ in atTop,∃E:List (Quad α),E.Sublist (U D) ∧
      Marked (W D) E X ∧ (W D).length^2 ≤ J*E.length ∧ D^2≤b*E.length ∧
      LargePlaces P p₁ X E) :
    ∃A:Set F,A.Finite ∧ ∃ᶠ D:ℕ in atTop,∃G:List (Quad α),G.Sublist (U D) ∧
      (W D).length^2 ≤ (4*J)*G.length ∧ ∃σ:α→F,(∀a,σ a≠0) ∧ Coefficients X G σ A := by
  obtain ⟨C,hc,hr⟩ := combine_costs h (b*2)
  refine ⟨_,hn.finite ((↑(24*J+1:ℕ):ℝ)*C),?_⟩
  apply (many.and_eventually hr).mono
  rintro D ⟨⟨E,hs,hm,hd,he,hl⟩,bad,hbad,hok⟩
  have hh : 2*pop (U D) bad ≤ E.length := by
    rw [mul_assoc] at hbad
    exact Nat.le_of_mul_le_mul_left (hbad.trans he) hb
  obtain ⟨S,G,_,hg,hm',hclean,hg',σ,hσ⟩ := clean_gauge hm hd hs hh
  refine ⟨G,hg.trans hs,hg',σ,hσ.nz,
    hσ.bounded hm'.g (hl.mono hg.subset) hn hc ?_⟩
  intro i
  obtain ⟨s,hs'⟩ := hok i
  exact ⟨s,fun e he => hs' e (hclean _ he)⟩

end
end CapShortGauge101

