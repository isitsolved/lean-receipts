import CapPackPatterns101
import CapFence101

namespace CapBoundedResidue101
open CapAD101 CapVal101 CapProtect101 CapProject101 CapAnchorForms101
open CapPairCharts101 CapAffineProject101 CapPackPatterns101
open CapBoundedCone101 (Units first)
noncomputable section
open Classical
set_option autoImplicit false
variable {F V I : Type} [Field F] {v : Place F} {s : List V}
    {E : List (Quad V)} {X : V → I → F} {z : I → F}
    {J M N : ℕ} {Y : V → XYZ → ℝ}
theorem trivial_cut [Fintype I] (r : FrameGraph s E Y)
    (h : Rows s E X F) (ht : ¬∃ u : F, u≠0 ∧ At v u 1) (z : I → F) :
    ∃ f : (I → F) →ₗ[F] F, pop E (Cut (CapLattice101.inside v X z)) =
      pop E (Mixed X f) := by
  let f : (I → F) →ₗ[F] F :=
    { toFun := dotProduct z
      map_add' := dotProduct_add z
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  refine ⟨f,count_test r ?_⟩
  intro a ha
  constructor
  · exact fun hz => .inl hz
  intro hh
  have nonpos (x : F) (hx : x≠0) : v.ord x ≤ 0 :=
    le_of_not_gt (fun hg => ht ⟨x,hx,.inr hg⟩)
  obtain ⟨i,hi,he⟩ := CapLattice101.height_hit v (h.nz _ ha)
  have h' := nonpos _ (inv_ne_zero hi)
  rw [CapLattice101.ord_inv _ hi,he] at h'
  by_contra hn
  exact ht ⟨_,hn,hh.lower (by omega)⟩

/-- The threshold for the characteristic is chosen after an upper bound on
the number of vertices. The lower size threshold is independent of it. -/
theorem bounded (aff : PhysicalAffine ℝ V) (hj : 0<J) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ (M : ℕ) (F : Type) [Field F] [Algebra ℚ F]
      [Algebra.IsAlgebraic ℚ F] [CharZero F] [Countable F],
    ∃ P : ℕ, ∀ {v : Place F} {I : Type} [Fintype I]
      {s : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ} {X : V → I → F}
      {z : I → F},
      n₀≤s.length → s.length≤M → FrameGraph s E Y → ThinLines s Y →
      Rows s E X F → Collinear X E → NoFlat X E → Units (first v) P →
      CapLattice101.primitive v z →
      J*pop E (Cut (CapLattice101.inside v X z)) < s.length^2 := by
  obtain ⟨n₁,h₁,a⟩ := actual_mixed aff hj
  obtain ⟨n₂,h₂,b⟩ := mixed_threshold hj
  obtain ⟨n₃,_,c⟩ := bounded_affine aff (J:=budget (4*J)) (by unfold budget;positivity)
  refine ⟨n₁+n₂+n₃,by omega,?_⟩
  intro M F i₁ i₂ i₃ i₄ i₅
  obtain ⟨P,hp⟩ := c M F
  refine ⟨P + price M,?_⟩
  intro v I fi s E Y X z lo hi real thin rows hl nf units hz
  by_cases hv : ∃ u : F, u≠0 ∧ At v u 1
  · have h := hp (by omega) hi real thin (units.down (Nat.le_add_right _ _))
    exact b (by omega) real rows hl nf
      (units.down ((price_mono hi).trans (Nat.le_add_left _ _))) h hv hz
  obtain ⟨f,hf⟩ := trivial_cut real rows hv z
  rw [hf]
  exact a (algebraic_plane F) (by omega) real thin rows f
def Graphs (s : List V) (E : List (Quad V)) :=
  ∃ (x y : V → ℝ) (Z : Quad V → ℝ × ℝ), CapChart101.Cap s x y ∧
    ∀ e∈E, ∀ a, attends e a → y a=(Z e).1*x a+(Z e).2

def scale (J N : ℕ) := 6*J*N+16

theorem conversion {n p l t : ℕ} (hj : 0<J) (hp : 0<p)
    (hd : n^2 ≤ J*p) (hn : p*scale J N*scale J N ≤ 6*n*n*l)
    (hs : t≤16*scale J N) (ht : l≤t*t) :
    N≤t ∧ t^2≤(1536*J)*l := by
  have bound : scale J N ^ 2 ≤ 6*J*l := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      p*scale J N^2 = p*scale J N*scale J N := by ring
      _ ≤ 6*n*n*l := hn
      _ = 6*l*n^2 := by ring
      _ ≤ 6*l*(J*p) := Nat.mul_le_mul_left _ hd
      _ = p*(6*J*l) := by ring
  constructor
  · have h' : 6*J*N^2 ≤ scale J N^2 := by
      calc
        6*J*N^2 ≤ (6*J)^2*N^2 := Nat.mul_le_mul_right _ (by rw [pow_two];exact Nat.le_mul_self _)
        _ = (6*J*N)^2 := by ring
        _ ≤ scale J N^2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    have h'' := Nat.le_of_mul_le_mul_left (h'.trans bound) (show 0<6*J by omega)
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [pow_two t]
    exact h''.trans ht
  calc
    t^2 ≤ (16*scale J N)^2 := Nat.pow_le_pow_left hs _
    _ = 256*scale J N^2 := by ring
    _ ≤ 256*(6*J*l) := Nat.mul_le_mul_left _ bound
    _ = 1536*J*l := by ring

theorem localize (r : FrameGraph s E Y) (graph : Graphs s E)
    (hj : 0<J) (hn : scale J N ≤ s.length) (P : Quad V → Prop)
    (bound : s.length^2 ≤ J*pop E P) :
    ∃ t : List V, ∃ l : List (Quad V), t.Sublist s ∧ l.Sublist E ∧ FrameGraph t l Y ∧
      N≤t.length ∧ t.length≤16*scale J N ∧ t.length^2 ≤ (1536*J)*pop l P := by
  obtain ⟨x,y,Z,cap,hz⟩ := graph
  let marks := E.filter (fun e => decide (P e))
  have sub : marks.Sublist E := List.filter_sublist
  rw [pop_filter] at bound
  change s.length^2 ≤ J*marks.length at bound
  have p : 0<marks.length := by
    by_contra! e
    rw [show marks.length=0 by omega,mul_zero] at bound
    have pos := Nat.pow_pos (n:=2) (show 0<s.length by unfold scale at hn;omega)
    omega
  obtain ⟨t,l,ht,_,hi,hl,_,hsize,mem⟩ :=
    CapFence101.graph_localization s x y cap r.nv marks Z (scale J N) (by unfold scale;omega) hn p
  have hle := hl.trans sub
  have on (e) (he : e∈l) (a) (ha : attends e a) : a∈t :=
    mem e he a (incident_mem r (hle.subset he) ha) (hz e (hle.subset he) a ha)
  have frame := r.restrict ht hle (fun e he =>
    ⟨on e he _ (.inl rfl),on e he _ (.inr (.inl rfl)),
      on e he _ (.inr (.inr (.inl rfl))),on e he _ (.inr (.inr (.inr rfl)))⟩)
  obtain ⟨lo,den⟩ := conversion hj p bound hsize hi (count_marks frame)
  have all : pop l P=l.length := by
    unfold pop
    rw [mass_congr (g:=fun _ => 1) (fun e he =>
      tick_true (of_decide_eq_true (List.mem_filter.mp (hl.subset he)).2)),mass_const,mul_one]
  exact ⟨t,l,ht,hle,frame,lo,hi,by rw [all];exact den⟩
/-- A single size and characteristic cutoff for every valuation,
primitive form, dimension, and individual real-backed admissible chart. -/
theorem uniform (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    [CharZero F] [Countable F] (aff : PhysicalAffine ℝ V) (hj : 0<J) :
    ∃ N P : ℕ, ∀ {v : Place F} {I : Type} [Fintype I] {s : List V}
      {E : List (Quad V)} {Y : V → XYZ → ℝ} {X : V → I → F} {z : I → F},
      N≤s.length → FrameGraph s E Y → ThinLines s Y → Graphs s E →
      Rows s E X F → Collinear X E → NoFlat X E → Units (first v) P →
      CapLattice101.primitive v z →
      J*pop E (Cut (CapLattice101.inside v X z)) < s.length^2 := by
  obtain ⟨n,_,h⟩ := bounded aff (J:=1536*J) (by omega)
  obtain ⟨P,small⟩ := h (16*scale J n) F
  refine ⟨scale J n,P,?_⟩
  intro v I fi s E Y X z hn r ht gr rows col nf hv hz
  by_contra! h
  obtain ⟨t,l,ts,le,f,lo,hi,den⟩ := localize r gr hj hn _ h
  have rows' : Rows t l X F :=
    ⟨fun _ ha => rows.nz _ (ts.subset ha),
      fun _ ha _ hb => rows.apart _ (ts.subset ha) _ (ts.subset hb),
      fun _ he => rows.line _ (le.subset he)⟩
  have col' : Collinear X l := fun _ he => col _ (le.subset he)
  have nf' : NoFlat X l := fun _ hmem => nf _ (fun _ he => le.subset (hmem he))
  exact (small lo hi f (ht.restrict f.nv ts.subset) rows' col' nf' hv hz).not_ge den
end
end CapBoundedResidue101
#print axioms CapBoundedResidue101.bounded
#print axioms CapBoundedResidue101.localize
#print axioms CapBoundedResidue101.uniform
