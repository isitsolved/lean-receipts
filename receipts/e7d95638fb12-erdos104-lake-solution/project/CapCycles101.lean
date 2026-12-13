import CapStable101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α : Type} [Field F]
  {V S : List α} {X : α → XYZ → F} {E G : List (Quad α)}
  {B C J K M L D N : Nat}

theorem retained_size (h : FrameGraph S G X)
    (hs : S.Sublist V) (hM : 0<M) (hL : 0<L)
    (hdense : V.length^2 ≤ M*E.length)
    (hloss : (2*L)*(E.length-G.length) ≤ E.length)
    (hn : 2*M*N ≤ V.length) (hN : 0<N) :
    0<G.length ∧ N ≤ S.length ∧ S.length^2 ≤ (2*M)*G.length := by
  have hpos : 0<V.length := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hM) hN) hn
  have h₂ := Nat.mul_le_mul_right (E.length-G.length) (show 2≤2*L by omega)
  have he : E.length ≤ 2*G.length := by omega
  rw [Nat.pow_two] at hdense
  have ht := Nat.le_trans hdense (Nat.mul_le_mul_left M he)
  rw [show M*(2*G.length)=(2*M)*G.length by grind] at ht
  have hup := Nat.le_trans (count_marks h) (Nat.mul_le_mul_left _ hs.length_le)
  refine ⟨?_,?_,?_⟩
  · have hnn := Nat.mul_pos hpos hpos
    exact Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le hnn ht)
  · have htop := Nat.le_trans ht (Nat.mul_le_mul_left (2*M) hup)
    rw [←Nat.mul_assoc] at htop
    have hm := Nat.le_of_mul_le_mul_right htop hpos
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hn hm) (Nat.mul_pos (by decide) hM)
  · rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul hs.length_le hs.length_le) ht

theorem combine_losses {e a g : Nat} (h₀ : (2*L)*(e-g) ≤ e)
    (h₁ : (2*L)*(g-a) ≤ g) (h₂ : g≤e) : L*(e-a) ≤ e := by
  have hh := Nat.mul_le_mul_left L (show e-a ≤ (e-g)+(g-a) by omega)
  rw [Nat.mul_add] at hh
  rw [Nat.mul_assoc] at h₀ h₁
  omega

variable {ω : Type} {v : ω → Place F} {Y : α → XYZ → F}

theorem FrameGraph.refined (h : FrameGraph V E X) (ref : Refines V E X Y) :
    FrameGraph V E Y := by
  refine ⟨⟨ref.tests.distinct h.g.points,h.g.properE,h.g.vertices⟩,
    refined_collinear h.g h.col ref,h.nv,h.nd,h.uq,?_⟩
  intro e he f hf hne
  obtain ⟨a,ha,hne'⟩ := h.apart _ he _ hf hne
  have hf' := h.g.vertices _ hf
  exact ⟨a,ha,ref.tests.three _ (incident_mem h he ha) _ hf'.1 _ hf'.2.1 hne'⟩

/-- The remaining two geometric tests are on actual large marked graphs,
not arbitrary projective realizations destroying original incidence. -/
structure PlaneTests (v : ω → Place F) (α : Type) (D N : Nat) : Prop where
  curve : ∀ (S : List α) G (Y : α → XYZ → F), FrameGraph S G Y → N ≤ S.length → ∀ q : Atom S Y plane D,
    pop G (doubleZero (zeros Y q.1)) ≤ S.length^2 / D^5
  support : ∀ (S : List α) G (Y : α → XYZ → F), FrameGraph S G Y → N ≤ S.length → ∀ w,
    pop G (fun e => 0 < R (distance Y v w) e) ≤ S.length^2 / D^21

def cycleCost (M L B C : Nat) :=
  transferCost (pruneK M (2*L) B) (pruneJ M (2*L)) B C

/-- Original, unpruned input. For each accuracy L choose J then B,C
from IX, next D then N from the geometric tests and finally the lower
bound on the input size. No stability, extension or height comparison
needs to be supplied on that input. -/
theorem full_field_cycles [IsCharP F 0] (d : Divisors v)
    (h : FrameGraph V E X) (hM : 0<M) (hL : 0<L)
    (hdense : V.length^2 ≤ M*E.length)
    (ix : BasisIX d α (pruneJ M (2*L)) B C) (hB : 0<B) (hC : 0<C)
    (hd : 2≤D) (ht : 336*(2*M)*((2*L+1)*cycleCost M L B C) ≤ D)
    (tests : PlaneTests v α D N)
    (hn : pruneScale M (2*L) B ≤ V.length) (hn' : 2*M*max N (D^10) ≤ V.length)
    (isConstant : F → Prop)
    (kernel : ∀ z : F, z ≠ 0 → (∀ w, (v w).ord z = 0) → isConstant z) :
    ∃ A : List (Quad α), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
      ∀ {a : α} {z : F} {t}, Walk X A a a z t → isConstant z := by
  obtain ⟨S,G,hs,hg,h',core,loss⟩ := stable_from_IX d h hM (by omega) hdense hn ix
  have hpos : 0 < D^10 := Nat.pow_pos (by omega)
  obtain ⟨ne,large,den⟩ := retained_size h' hs hM hL hdense loss hn' (by omega)
  obtain ⟨Y,H,ref,hH,hmin⟩ := minimal_exists d X h'.g.properE h'.g.vertices
  have g := h'.refined ref
  have hc := refined_core h'.g h'.col ref core
  have tr := homogeneous_transfer d g.g g.col g.nv g.nd g.uq ne hc ix hmin
  have di : DispersionInput S Y G (chosen d S Y) (distance Y v) .six (2*M) D :=
    ⟨hd,by omega,g.nv,g.nd,g.g.properE,g.g.vertices,g.uq,den,
     tests.curve _ _ _ g (by omega),fun w _ => tests.support _ _ _ g (by omega) w⟩
  have pos : 0 < cycleCost M L B C :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB) hC) (by omega)
  obtain ⟨A,hA,hcut,hgood⟩ :=
    constant_cycles d g.g.points hH di _ (2*L) pos ht tr isConstant kernel
  exact ⟨A,hA.trans hg,combine_losses loss hcut hg.length_le,fun walk =>
    hgood (ref.cycles h'.g.properE h'.g.vertices (fun _ he => hA.subset he) walk)⟩

end
end CapVal101
#print axioms CapVal101.full_field_cycles
