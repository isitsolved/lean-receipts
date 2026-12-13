import CapProtectMin101

/- Fixed-field reduction requiring only incidence bounds for the
original real-backed cap. No field-universal two-on-curve hypothesis. -/
namespace CapProtect101
open Lean.Grind Classical CapRank101 CapCart101 CapVal101 CapProjectionIX101
open CapAD101 (Quad proper edges pop)
open CapPacking101 (distance_clear ClearWindow)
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


variable {C : Nat}

theorem shielded_cycles  (k : Scalars d R₀) (hc₀ : Complete R₀) (res : ConstantResidue d)
    (cap : R₀ → R₀)
    (hM : 0<M) (hL : 0<L)
    (anchors : AnchorIX d V (pruneJ M (2*L)) B C) (hB : 0<B)
    (hd : 2≤D)
    (ht : 336*(2*M)*((2*L+1)*cycleCost M L B (anchorCost B C)) ≤ D)
    (isConstant : K → Prop)
    (kernel : ∀ z : K, z ≠ 0 → (∀ w, (v w).ord z = 0) → isConstant z) :
    ∃ n₀ : Nat, ∀ (U : List V) E (X : V → XYZ → K),
      n₀ ≤ U.length → FrameGraph U E X → CurveBound U X E (2*M*D) →
      U.length^2 ≤ M*E.length → ClearWindow cap U E →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : K} {t}, Walk X A a a z t → isConstant z := by
  haveI := k.char0
  obtain ⟨m₀,hm₀,support⟩ := distance_clear (V:=V) k hc₀ res cap (show 0<D by omega)
  let H₀ := max m₀ (D^10)
  refine ⟨max (pruneScale M (2*L) B) (2*M*H₀),?_⟩
  intro V E X hn h curves dense affine
  have ix := anchor_basis d anchors
  obtain ⟨S,G,hs,hg,h',core,loss⟩ :=
    stable_from_IX d h hM (by omega) dense (by omega) ix
  obtain ⟨ne,large,den⟩ := retained_size h' hs hM hL dense loss
    (show 2*M*H₀ ≤ V.length by omega) (by unfold H₀; omega)
  unfold H₀ at large
  obtain ⟨Y,H,ref,keep,hH,hmin⟩ := shield_exists d D X h'.g.properE h'.g.vertices
  have g := h'.refined ref
  have hc := refined_core h'.g h'.col ref core
  have tr := shield_transfer d g.g g.col g.nv g.nd g.uq ne hc ix hmin
  have cu := crop h' hg hM (show 0<D by omega) (survivor_ratio h' hL dense loss) curves
  have curve := keep.curve h'.g.vertices cu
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


/-- The degree bound P is fixed before choosing the requested test
window. The only curve test is on X itself at degree P. -/
theorem uniform (k : Scalars d R₀) (hc : Complete R₀) (res : ConstantResidue d)
    (cap : R₀ → R₀) (hM : 0<M) (hL : 0<L) :
    ∃ P n₀ : Nat, 2≤P ∧ ∀ (s : List V) E (X : V → XYZ → K),
      n₀ ≤ s.length → FrameGraph s E X → CurveBound s X E P →
      s.length^2 ≤ M*E.length → ClearWindow cap s E →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : K} {t}, Walk X A a a z t → IsScalar k z := by
  by_cases pos : ∃ z, 0<sizeH d z
  · obtain ⟨z,hz⟩ := pos
    let D := testRate M L (sizeH d z)
    have hD : 2≤D := Nat.le_add_right _ _
    have anchor := complex_anchor (α:=V) k hc res hz (pruneJ M (2*L))
    obtain ⟨n₀,run⟩ := shielded_cycles k hc res cap hM hL anchor
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _)))
      hD (Nat.le_add_left _ _) (IsScalar k) k.no_divisor
    exact ⟨2*M*D,n₀,Nat.le_trans hD (Nat.le_mul_of_pos_left _ (by omega)),run⟩
  refine ⟨2,0,by decide,?_⟩
  intro s E X _ _ _ _ _
  refine ⟨E,List.Sublist.refl _,by simp,?_⟩
  intro a x t _
  exact k.split x (Nat.eq_zero_of_not_pos (fun h => pos ⟨x,h⟩))

def PhysicalAffine (R₀ V : Type) [Field R₀] [LE R₀] [LT R₀] :=
  ∃ cap : R₀ → R₀, ∀ (s : List V) E (Y : V → XYZ → R₀),
    FrameGraph s E Y → ThinLines s Y → ClearWindow cap s E

theorem backed (k : Scalars d R₀) (hc : Complete R₀) (res : ConstantResidue d)
    (hM : 0<M) (hL : 0<L)
    (curves : ∀ P, 2≤P → ∃ N, CurveTail R₀ V P N)
    (aff : PhysicalAffine R₀ V) :
    ∃ P n₀ : Nat, 2≤P ∧ ∀ (s : List V) E (X : V → XYZ → K),
      n₀ ≤ s.length → FrameGraph s E X → s.length^2 ≤ M*E.length →
      (∃ Y : V → XYZ → R₀, FrameGraph s E Y ∧ ThinLines s Y ∧ Keeps P s Y X) →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : K} {t}, Walk X A a a z t → IsScalar k z := by
  obtain ⟨cap,ha⟩ := aff
  obtain ⟨P,n₀,hP,run⟩ := uniform (V:=V) k hc res cap hM hL
  obtain ⟨N,hn⟩ := curves P hP
  refine ⟨P,max N n₀,hP,?_⟩
  rintro s E X hlen h dense ⟨Y,g,thin,keep⟩
  exact run s E X (by omega) h (keep.curve g.g.vertices (hn s E Y g thin (by omega)))
    dense (ha s E Y g thin)


variable {X : V → XYZ → K} {Y : V → XYZ → F}

theorem CopyRel.add (ρ : CopyRel F K) {a b : F} {u w : K}
    (ha : ρ.rel a u) (hb : ρ.rel b w) : ρ.rel (a+b) (u+w) := by
  have hz := ρ.sub ρ.one ρ.one
  have h := ρ.sub ha (ρ.sub hz hb)
  rw [show a-(1-1-b)=a+b by grind,show u-(1-1-w)=u+w by grind] at h
  exact h

theorem CopyRel.wedge (ρ : CopyRel F K)
    {a b : XYZ → F} {u w : XYZ → K}
    (ha : ∀ j, ρ.rel (a j) (u j)) (hb : ∀ j, ρ.rel (b j) (w j)) (i j : XYZ) :
    ρ.rel (CapVal101.wedge a b i j) (CapVal101.wedge u w i j) :=
  ρ.sub (ρ.mul (ha i) (hb j)) (ρ.mul (ha j) (hb i))

theorem CopyRel.orient (ρ : CopyRel F K)
    {a b c : XYZ → F} {u w z : XYZ → K}
    (ha : ∀ j, ρ.rel (a j) (u j)) (hb : ∀ j, ρ.rel (b j) (w j))
    (hc : ∀ j, ρ.rel (c j) (z j)) : ρ.rel (orient3 a b c) (orient3 u w z) :=
  ρ.add (ρ.sub (ρ.mul (ha _) (ρ.wedge hb hc _ _)) (ρ.mul (ha _) (ρ.wedge hb hc _ _)))
    (ρ.mul (ha _) (ρ.wedge hb hc _ _))

theorem CopyRel.frame (ρ : CopyRel F K) (hz : ∀ u, ρ.rel 0 u → u=0)
    (graph : FrameGraph s E Y) (coords : ∀ i∈s, ∀ j, ρ.rel (Y i j) (X i j)) :
    FrameGraph s E X := by
  have distinct : DistinctPoints s X := by
    constructor
    · intro i hi
      obtain ⟨j,hj⟩ := graph.g.points.nz i hi
      exact ⟨j,ρ.nz (coords i hi j) hj⟩
    intro a ha b hb ne
    obtain ⟨i,j,h⟩ := graph.g.points.distinct a ha b hb ne
    exact ⟨i,j,ρ.nz (ρ.wedge (coords _ ha) (coords _ hb) i j) h⟩
  refine ⟨⟨distinct,graph.g.properE,graph.g.vertices⟩,?_,graph.nv,graph.nd,graph.uq,?_⟩
  · intro e he z hatt
    obtain ⟨ha,hb,_⟩ := graph.g.vertices e he
    have hz' := incident_mem graph he hatt
    obtain ⟨r,t,h⟩ := graph.col e he z hatt
    obtain ⟨i,j,ne⟩ := distinct.distinct e.a ha e.b hb (fun h => (List.nodup_cons.mp (graph.g.properE e he)).1 (by simp [h]))
    refine ⟨CapVal101.wedge (X z) (X e.b) i j/CapVal101.wedge (X e.a) (X e.b) i j,
      CapVal101.wedge (X e.a) (X z) i j/CapVal101.wedge (X e.a) (X e.b) i j,?_⟩
    intro k
    have hr := ρ.sub (ρ.mul (ρ.wedge (coords _ ha) (coords _ hb) i j) (coords _ hz' k))
      (ρ.add (ρ.mul (ρ.wedge (coords _ hz') (coords _ hb) i j) (coords _ ha k))
        (ρ.mul (ρ.wedge (coords _ ha) (coords _ hz') i j) (coords _ hb k)))
    have heq : CapVal101.wedge (Y e.a) (Y e.b) i j*Y z k -
        (CapVal101.wedge (Y z) (Y e.b) i j*Y e.a k + CapVal101.wedge (Y e.a) (Y z) i j*Y e.b k)=0 := by
      unfold CapVal101.wedge
      rw [h i,h j,h k]
      grind
    rw [heq] at hr
    have := hz _ hr
    grind
  intro e he f hf ne
  obtain ⟨z,hz',h⟩ := graph.apart e he f hf ne
  obtain ⟨ha,hb,_⟩ := graph.g.vertices f hf
  exact ⟨z,hz',ρ.nz (ρ.orient (coords _ (incident_mem graph he hz')) (coords _ ha)
    (coords _ hb)) h⟩


/-- Field relation version: the witnesses can be picked independently
on each finite window provided its actual coordinates admit the
partial field correspondence. Full subfield isomorphism not required. -/
theorem copied (k : Scalars d R₀) (hc : Complete R₀) (res : ConstantResidue d)
    (hM : 0<M) (hL : 0<L)
    (curves : ∀ P, 2≤P → ∃ N, CurveTail R₀ V P N)
    (aff : PhysicalAffine R₀ V) :
    ∃ n₀ : Nat, ∀ (s : List V) E (X : V → XYZ → K) (Y : V → XYZ → R₀),
      n₀ ≤ s.length → FrameGraph s E Y → ThinLines s Y → s.length^2 ≤ M*E.length →
      ∀ ρ : CopyRel R₀ K, (∀ u, ρ.rel 0 u → u=0) →
      (∀ i∈s, ∀ j, ρ.rel (Y i j) (X i j)) →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : K} {t}, Walk X A a a z t → IsScalar k z := by
  obtain ⟨P,n₀,_,run⟩ := backed k hc res hM hL curves aff
  exact ⟨n₀,fun s E X Y hn g thin dense ρ hz h =>
    run s E X hn (ρ.frame hz g h) dense ⟨Y,g,thin,Keeps.copy ρ h P⟩⟩

end
end CapProtect101
#print axioms CapProtect101.shielded_cycles
#print axioms CapProtect101.uniform
#print axioms CapProtect101.backed
#print axioms CapProtect101.CopyRel.frame
#print axioms CapProtect101.copied
