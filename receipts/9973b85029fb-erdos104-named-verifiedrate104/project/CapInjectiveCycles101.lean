import CapRectColour101
import CapResiduePlane101

/- Six-pair place support via a uniform injective affine incidence bound
on actual subgraphs and their relabelled records. -/
namespace CapPacking101
open Lean.Grind Classical CapRank101 CapCart101 CapVal101 CapProjectionIX101
open CapAD101 (Quad proper edges pop)
open CapAffineProject101 (Pattern budget pop_le pattern_tail)
open CapSector101 (Plane hereditary)
open CapWide101 (Accumulates)
open CapBall101 (Four)
open CapChart101 (Role)
noncomputable section
set_option maxHeartbeats 1300000
variable {K F V ω R₀ : Type} [Field K] [Field F] [Field R₀] [LE R₀] [LT R₀]
  [Std.IsLinearOrder R₀] [Std.LawfulOrderLT R₀] [OrderedRing R₀]
  {v : ω → Place K} {d : Divisors v} {s S : List V} {E G : List (Quad V)}
  {N B D M L : Nat} {cap : R₀ → R₀}

open CapWindowIX101 (ConstantResidue)
open CapBall101 (Reorder convert)
open CapAD101 (mass_elem Q R)
open CapOrder101 (Complete)


/-- The only remaining affine incidence hypothesis. The original real
backing, if used to prove it, need not be re-chosen after the cut. -/
def ClearWindow (cap : R₀ → R₀) (s : List V) (E : List (Quad V)) :=
  ∀ {A : Type} [Field A], Plane A R₀ →
    ∀ {S : List V} {r : List (Quad V)} {q : Quad V → Four V}
      {role : V → Role} {x y : V → A} {g d b : R₀},
    S.Sublist s → r.Sublist E → (∀ i∈r, Reorder (convert i) (q i)) →
    Pattern S r q role x → (∀ i∈r, CapAffineSplit101.Incides x y (q i)) →
    InjectiveLabels S r q x y → Gauge (vol R₀ r) (profile R₀ S r q) g d →
    0<b → b≤d → vol R₀ r≤cap b

omit [Std.IsLinearOrder R₀] [Std.LawfulOrderLT R₀] [OrderedRing R₀] in
theorem ClearWindow.localized (h : ClearWindow cap s E) (hs : S.Sublist s) (he : G.Sublist E) :
    ClearWindow cap S G := by
  intro A inst π t r q role x y g d b ht hr ord pat inc inj hg hb hd
  exact h π (ht.trans hs) (hr.trans he) ord pat inc inj hg hb hd

omit [Std.IsLinearOrder R₀] [Std.LawfulOrderLT R₀] [OrderedRing R₀] in
theorem ClearWindow.clear (h : ClearWindow cap s E) (π : Plane F R₀)
    {q : Quad V → Four V} {role : V → Role} {x : V → F}
    (sub : G.Sublist E) (ord : ∀ i∈G, Reorder (convert i) (q i))
    (pat : Pattern s G q role x) : ClearAt cap s G q x := by
  intro r hr y g d b inc inj hg hb hd
  exact h π (List.Sublist.refl _) (hr.trans sub) (fun _ hi => ord _ (hr.subset hi))
    (hereditary pat hr) inc inj hg hb hd

theorem distance_clear (k : Scalars d R₀) (hc : Complete R₀) (res : ConstantResidue d)
    (cap : R₀ → R₀) (hD : 0<D) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧ ∀ (s : List V) E (X : V → XYZ → K),
      FrameGraph s E X → m₀ ≤ s.length → ClearWindow cap s E → DistanceTest d s X E D := by
  haveI := k.char0
  let B := D^21
  have hB : 0<B := Nat.pow_pos hD
  have root := complete_roots hc
  have acc := complete_accumulates hc
  obtain ⟨m₀,h₀,sup⟩ := CapProject101.support root acc (by omega : 0<2*B)
  have hb : 0<budget B := by
    unfold budget
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)) (by decide)
  obtain ⟨N,hN,bd⟩ := injective_reduction root acc cap hb
  refine ⟨max m₀ N,by omega,?_⟩
  intro s E X h hn clear w hw
  obtain ⟨p⟩ := chosen_points d h.g.points (H:=CapAD101.mass s (pointHeight d s X))
    (fun _ hi => mass_elem hi _)
  have h₁ : pop E (fun e => 0<Q (distance X v w) e)≤s.length^2/(2*B) :=
    sup p (by omega) h.nv h.nd h.g.properE h.g.vertices h.uq h.col h.noFlat
      (fun u _ => divisor_residue_zero d u) w hw
  have h₂ : pop E (CapTriple101.tail (distance X v w))≤s.length^2/(2*B) := by
    by_cases ht : 0<pop E (CapTriple101.tail (distance X v w))
    · obtain ⟨r,q,role,x,sub,ord,pat,hsz⟩ := pattern_tail (CapForm101.data_of_points p w hw)
        (divisor_residue_zero d w) (p.close w hw) h.nv (by omega) h.nd h.g.properE
        h.g.vertices h.uq h.col h.noFlat ht
      let π := k.residuePlane res w
      have hh := bd π h.nv (by omega) pat (clear.clear π sub ord pat)
      unfold budget at hh
      rw [Nat.mul_assoc _ 256 r.length] at hh
      apply CapQBound101.transfer (by omega : 0<2*B) _ hh
      rw [show (256^4*8)*s.length^6*(256*r.length)=
        (256^5*8)*s.length^6*r.length by grind]
      exact hsz
    exact Nat.le_trans (Nat.le_of_not_gt ht) (Nat.zero_le _)
  rw [Nat.le_div_iff_mul_le hB]
  rw [Nat.le_div_iff_mul_le (by omega : 0<2*B)] at h₁ h₂
  have h₃ := Nat.mul_le_mul_right B (pop_le E (distance X v w))
  change pop E (fun e => 0<R (distance X v w) e)*B ≤ s.length^2
  grind


variable {C : Nat}

theorem retained_cycles  (k : Scalars d R₀) (hc₀ : Complete R₀) (res : ConstantResidue d)
    (cap : R₀ → R₀)
    (hM : 0<M) (hL : 0<L)
    (anchors : AnchorIX d V (pruneJ M (2*L)) B C) (hB : 0<B)
    (hd : 2≤D)
    (ht : 336*(2*M)*((2*L+1)*cycleCost M L B (anchorCost B C)) ≤ D)
    (curves : CurveTail K V D N)
    (isConstant : K → Prop)
    (kernel : ∀ z : K, z ≠ 0 → (∀ w, (v w).ord z = 0) → isConstant z) :
    ∃ n₀ : Nat, ∀ (U : List V) E (X : V → XYZ → K),
      n₀ ≤ U.length → FrameGraph U E X → ThinLines U X →
      U.length^2 ≤ M*E.length → ClearWindow cap U E →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : K} {t}, Walk X A a a z t → isConstant z := by
  haveI := k.char0
  obtain ⟨m₀,hm₀,support⟩ := distance_clear (V:=V) k hc₀ res cap (show 0<D by omega)
  let H₀ := max N (max m₀ (D^10))
  refine ⟨max (pruneScale M (2*L) B) (2*M*H₀),?_⟩
  intro V E X hn h thin dense affine
  have ix := anchor_basis d anchors
  obtain ⟨S,G,hs,hg,h',core,loss⟩ :=
    stable_from_IX d h hM (by omega) dense (by omega) ix
  obtain ⟨ne,large,den⟩ := retained_size h' hs hM hL dense loss
    (show 2*M*H₀ ≤ V.length by omega) (by unfold H₀; omega)
  unfold H₀ at large
  obtain ⟨Y,H,ref,hH,hmin⟩ := minimal_exists d X h'.g.properE h'.g.vertices
  have g := h'.refined ref
  have hc := refined_core h'.g h'.col ref core
  have tr := homogeneous_transfer d g.g g.col g.nv g.nd g.uq ne hc ix hmin
  have curve := curves S G Y g
    ((thin.restrict h'.nv hs.subset).preserve ref.tests) (by omega)
  have sup := support S G Y g (by omega) (affine.localized hs hg)
  have di : DispersionInput S Y G (chosen d S Y) (distance Y v) .six (2*M) D :=
    ⟨hd,by omega,g.nv,g.nd,g.g.properE,g.g.vertices,g.uq,den,curve_atoms curve,sup⟩
  have hC : 0 < anchorCost B C := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have pos : 0 < cycleCost M L B (anchorCost B C) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB) hC) (by omega)
  obtain ⟨A,hA,hcut,hgood⟩ :=
    constant_cycles d g.g.points hH di _ (2*L) pos ht tr isConstant kernel
  exact ⟨A,hA.trans hg,combine_losses loss hcut hg.length_le,fun walk =>
    hgood (ref.cycles h'.g.properE h'.g.vertices (fun _ he => hA.subset he) walk)⟩


/-- All estimates are uniform in the eventual window. No support
hypothesis about places is assumed; the outstanding geometric inputs
are just the curve cap and the injective affine model cap. -/
theorem scalar_cycles (k : Scalars d R₀) (hc : Complete R₀) (res : ConstantResidue d)
    (cap : R₀ → R₀) (hM : 0<M) (hL : 0<L)
    (curves : ∀ D, 2≤D → ∃ N, CurveTail K V D N) :
    ∃ n₀ : Nat, ∀ (s : List V) E (X : V → XYZ → K),
      n₀ ≤ s.length → FrameGraph s E X → ThinLines s X →
      s.length^2 ≤ M*E.length → ClearWindow cap s E →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : K} {t}, Walk X A a a z t → IsScalar k z := by
  by_cases pos : ∃ z, 0<sizeH d z
  · obtain ⟨z,hz⟩ := pos
    let D := testRate M L (sizeH d z)
    have hD : 2≤D := Nat.le_add_right _ _
    obtain ⟨N,hn⟩ := curves D hD
    have anchor := complex_anchor (α:=V) k hc res hz (pruneJ M (2*L))
    exact retained_cycles k hc res cap hM hL anchor
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _)))
      hD (Nat.le_add_left _ _) hn (IsScalar k) k.no_divisor
  refine ⟨0,?_⟩
  intro s E X _ _ _ _ _
  refine ⟨E,List.Sublist.refl _,by simp,?_⟩
  intro a x t _
  exact k.split x (Nat.eq_zero_of_not_pos (fun h => pos ⟨x,h⟩))

end
end CapPacking101
#print axioms CapPacking101.distance_clear
#print axioms CapPacking101.retained_cycles
#print axioms CapPacking101.scalar_cycles
