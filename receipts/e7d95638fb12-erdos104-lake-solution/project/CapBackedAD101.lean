import CapCycles101
import CapCoverIX101
import CapAffineProject101

/- Attach projective residue support to the actual no-five descent.
The unproved affine-pattern and curve-incidence bounds remain explicit. -/

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Field F]
  {V S : List α} {X Y : α → XYZ → F} {E G : List (Quad α)}
  {v : ω → Place F} {B C J L T M N D : Nat}

theorem zero_height_orders (d : Divisors v) {x : F} (hx : x ≠ 0)
    (hh : sizeH d x=0) (w : ω) : (v w).ord x = 0 := by
  have nd : [w].Nodup := by simp
  have h₁ := debt_le d nd x
  have h₂ := credit_le d nd hx
  simp only [mass_cons,mass_nil,hh,debt,if_neg hx,pole] at h₁ h₂
  omega

theorem divisor_residue_zero [IsCharP F 0] (d : Divisors v) (w : ω) :
    CapResidue101.ResidueZero (v w) := by
  intro n hn
  have he : CapWide101.cnt F n = cn F n := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [CapWide101.cnt_succ,ih]
      exact (Semiring.ofNat_add n 1).symm
  have hc : cn F n ≠ cn F 0 := by
    intro hh
    rw [cn,cn,IsCharP.ofNat_ext_iff 0] at hh
    simp at hh
    omega
  rw [he]
  exact ⟨hc,zero_height_orders d hc (cn_size d n) w⟩

def ThinLines (V : List α) (X : α → XYZ → F) :=
  ∀ a ∈ V, ∀ b ∈ V, a ≠ b → pop V (fun z => orient3 (X z) (X a) (X b) = 0) ≤ 4

theorem ThinLines.restrict (thin : ThinLines V X) (nd : S.Nodup) (hs : S ⊆ V) :
    ThinLines S X :=
  fun a ha b hb hn => Nat.le_trans
    (mass_subset nd (fun _ hm => hs hm) (fun z => tick (orient3 (X z) (X a) (X b)=0)))
    (thin _ (hs ha) _ (hs hb) hn)

theorem ThinLines.preserve (thin : ThinLines V X) (tests : Preserves V X Y) :
    ThinLines V Y := by
  intro a ha b hb hn
  apply Nat.le_trans _ (thin a ha b hb hn)
  apply mass_mono
  intro z hz
  by_cases h : orient3 (X z) (X a) (X b) = 0
  · rw [tick_true h]; exact tick_le _
  · rw [tick_false (tests.three z hz a ha b hb h)]; omega

theorem FrameGraph.noFlat (h : FrameGraph V E X) : CapProject101.NoFlat X E := by
  intro U hu hne a b _ hall
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil U hne
  refine ⟨f.a,?_⟩
  intro e he
  by_cases hfe : e=f
  · subst e; exact Or.inl rfl
  obtain ⟨z,hz,hnot⟩ := h.apart e (hu he) f (hu hf) hfe
  obtain ⟨_,_,h₁⟩ := hall f hf f.a (Or.inl rfl)
  obtain ⟨_,_,h₂⟩ := hall f hf f.b (Or.inr (Or.inl rfl))
  obtain ⟨_,_,h₃⟩ := hall e he z hz
  rw [orient_change_right h₁ h₂,span_orient_zero h₃] at hnot
  grind

theorem Covec.expand {s : List Nat} (l : Covec F s) (nd : s.Nodup) (x : Row F) :
    l.val x = fs s (fun j => x j*l.val (basisRow F j)) := by
  suffices ∀ t : List Nat, t.Nodup → ∀ y : Row F, (∀ i ∈ s, i ∉ t → y i=0) →
      l.val y = fs t (fun j => y j*l.val (basisRow F j)) from
    this s nd x (fun _ hi hn => False.elim (hn hi))
  intro t
  induction t with
  | nil =>
    intro _ y hz
    exact l.zero _ (fun i hi => hz i hi (by simp))
  | cons a t ih =>
    intro nt y hz
    obtain ⟨ha,nt'⟩ := List.nodup_cons.mp nt
    let u := replaceRow y (basisRow F a) (y a)
    have hrest : ∀ i, a ≠ i → u i=y i := by
      intro i hn
      simp only [u,replaceRow,basisRow,if_neg hn]
      grind
    have hu : ∀ i ∈ s, i ∉ t → u i=0 := by
      intro i hi hnt
      by_cases he : a=i
      · subst i; simp only [u,replaceRow,basisRow,if_true]; grind
      · rw [hrest _ he]
        exact hz i hi (by simp [Ne.symm he,hnt])
    have hh := ih nt' u hu
    have he : fs t (fun j => u j*l.val (basisRow F j)) =
        fs t (fun j => y j*l.val (basisRow F j)) := by
      exact fs_congr (fun i hi => by rw [hrest _ (fun hn => ha (hn ▸ hi))])
    rw [he,show u=replaceRow y (basisRow F a) (y a) from rfl,l.sub] at hh
    rw [fs_cons,←hh]
    grind

def poly101 (n : Nat) (c : Nat → F) (x : XYZ → F) :=
  fs (plane n).cols (fun j => word x ((plane n).mon j) * c j)

/-- A true low-degree curve condition on a no-five graph over F.
The columns enumerate *all* ternary monomials up to permutation, without
duplicates, by plane_full and plane_unique. -/
def CurveBound (V : List α) (X : α → XYZ → F) (E : List (Quad α)) (D : Nat) :=
  ∀ n : Nat, 0<n → n≤D → ∀ c : Nat → F, (∃ j ∈ (plane n).cols, c j ≠ 0) →
    pop E (doubleZero (fun a => poly101 n c (X a)=0)) ≤ V.length^2 / D^5

theorem curve_atoms (h : CurveBound V X E D) (q : Atom V X plane D) :
    pop E (doubleZero (zeros X q.1)) ≤ V.length^2 / D^5 := by
  let l := q.1.form
  let c := fun j => l.val (basisRow F j)
  obtain ⟨x,hx⟩ := q.1.nz
  have htest : zeros X q.1 = fun a => poly101 q.1.deg c (X a)=0 := by
    funext a
    unfold zeros
    rw [q.1.form.expand (plane q.1.deg).nd]
    rfl
  rw [htest]
  exact h q.1.deg q.1.pos q.1.cap c (cov_basis l hx)

variable {R₀ : Type} [Field R₀] [LE R₀] [LT R₀] [Std.IsLinearOrder R₀]
  [Std.LawfulOrderLT R₀] [OrderedRing R₀]

def AffineTest (V : List α) (E : List (Quad α)) (D : Nat) :=
  CapAffineProject101.AffineSmall V E (CapAffineProject101.budget (D^21))

def DistanceTest (d : Divisors v) (V : List α) (X : α → XYZ → F)
    (E : List (Quad α)) (D : Nat) :=
  ∀ w ∈ chosen d V X, pop E (fun e => 0 < R (distance X v w) e) ≤ V.length^2 / D^21

theorem support_from_affine [IsCharP F 0] (d : Divisors v)
    (hr : CapRank101.PositiveRoots R₀) (ha : CapWide101.Accumulates R₀)
    (hD : 0<D) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧ ∀ (V : List α) E (X : α → XYZ → F),
      FrameGraph V E X → m₀ ≤ V.length → AffineTest V E D → DistanceTest d V X E D := by
  obtain ⟨m₀,h₀,sup⟩ := CapAffineProject101.support_six hr ha (Nat.pow_pos hD : 0<D^21)
  refine ⟨m₀,h₀,?_⟩
  intro V E X h hn ht
  obtain ⟨p⟩ := chosen_points d h.g.points (H:=mass V (pointHeight d V X))
    (fun _ hi => mass_elem hi _)
  exact sup p hn h.nv h.nd h.g.properE h.g.vertices h.uq h.col h.noFlat
    (fun w _ => divisor_residue_zero d w) ht

def CurveTail (F α : Type) [Field F] (D N : Nat) :=
  ∀ (S : List α) G (Y : α → XYZ → F), FrameGraph S G Y →
    ThinLines S Y → N ≤ S.length → CurveBound S Y G D

/-- This test is imposed only along the original subgraphs; in
particular any additional real backing is inherited by restriction. -/
def AffineTail (V : List α) (E : List (Quad α)) (D N : Nat) :=
  ∀ (S : List α) G, S.Sublist V → G.Sublist E →
    (∀ e ∈ G, e.a ∈ S ∧ e.b ∈ S ∧ e.c ∈ S ∧ e.d ∈ S) →
    N ≤ S.length → AffineTest S G D

/-- Fixed-field reduction with explicit numerical order of choices.
No abstract PlaneTests or separate residue characteristic hypothesis.
Closed walks are in the ORIGINAL realization. -/
theorem backed_field_cycles [IsCharP F 0] (d : Divisors v)
    (hr : CapRank101.PositiveRoots R₀) (ha : CapWide101.Accumulates R₀)
    (hM : 0<M) (hL : 0<L)
    (anchors : AnchorIX d α (pruneJ M (2*L)) B C) (hB : 0<B)
    (hd : 2≤D)
    (ht : 336*(2*M)*((2*L+1)*cycleCost M L B (anchorCost B C)) ≤ D)
    (curves : CurveTail F α D N)
    (isConstant : F → Prop)
    (kernel : ∀ z : F, z ≠ 0 → (∀ w, (v w).ord z = 0) → isConstant z) :
    ∃ n₀ : Nat, ∀ (V : List α) E (X : α → XYZ → F),
      n₀ ≤ V.length → FrameGraph V E X → ThinLines V X →
      V.length^2 ≤ M*E.length → AffineTail V E D N →
      ∃ A : List (Quad α), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : α} {z : F} {t}, Walk X A a a z t → isConstant z := by
  obtain ⟨m₀,hm₀,support⟩ := support_from_affine (α:=α) d hr ha (show 0<D by omega)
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
  have sup := support S G Y g (by omega) (affine _ _ hs hg h'.g.vertices (by omega))
  have di : DispersionInput S Y G (chosen d S Y) (distance Y v) .six (2*M) D :=
    ⟨hd,by omega,g.nv,g.nd,g.g.properE,g.g.vertices,g.uq,den,curve_atoms curve,sup⟩
  have hC : 0 < anchorCost B C := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have pos : 0 < cycleCost M L B (anchorCost B C) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB) hC) (by omega)
  obtain ⟨A,hA,hcut,hgood⟩ :=
    constant_cycles d g.g.points hH di _ (2*L) pos ht tr isConstant kernel
  exact ⟨A,hA.trans hg,combine_losses loss hcut hg.length_le,fun walk =>
    hgood (ref.cycles h'.g.properE h'.g.vertices (fun _ he => hA.subset he) walk)⟩

end
end CapVal101
#print axioms CapVal101.divisor_residue_zero
#print axioms CapVal101.Covec.expand
#print axioms CapVal101.curve_atoms
#print axioms CapVal101.support_from_affine
#print axioms CapVal101.backed_field_cycles
