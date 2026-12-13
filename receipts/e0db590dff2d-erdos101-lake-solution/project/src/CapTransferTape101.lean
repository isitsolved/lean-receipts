import CapTickets101

namespace CapTransferTape101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101
  CapLinearTape101 CapFieldList101 CapFrameTape101 CapLattice101 CapRankTape101 CapDefects101 CapRoutes101 CapLinked101 CapFoot101 CapDensity101 CapTickets101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop}
  {q r d b D c p₀ m : ℕ} {k : IntermediateField ℚ G}


variable {s : Site} {e p : Ref}

theorem shifted_subset {O : Ref → Prop} {S : Finset Ref}
    (C : Core ν L M q) (hm : ∀ p,O p → M (moveRef s p)) (hs : delta D s)
    (hn : ∀ a : S,near D a (shift s ν)) (hu : ∀ a : S,∃ u,Goes (shift s ν) O a e u) :
    let f : S → Ref := fun a => centerMap ν s a
    let J := Finset.univ.image f
    J⊆carriers ν L (2*D) ∧ Set.BijOn f (Finset.univ : Finset S) J := by
  let N : Ref → Prop := fun a => L (moveRef s a)
  have hg (a : S) : a.1∈carriers (shift s ν) N D := by
    obtain ⟨u,hw⟩ := hu a
    have h := (owns_move C.lim.coherent s a u.1).mp hw.2.1.2.1
    exact (mem_carriers (C.lim.shifted s)).mpr ⟨C.carries h (hm _ hw.1),hw.2.1.1,hn a⟩
  refine ⟨?_,fun a _ => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact center_maps C (fun _ h => h) hs (hg i)
  · intro a _ b _ he
    exact Subtype.ext (center_injOn C.lim (hg a) (hg b) he)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨i,hi,rfl⟩

variable (T : Model F (observer F) ν (CapTickets101.lines q e ν) (CapTickets101.marks q e ν))
  (H : Paths ν (CapTickets101.lines q e ν) (CapTickets101.marks q e ν))
  {P : ℕ → Place (coeff T) → Prop}

theorem redeem (S : Sample ν (CapTickets101.lines q e ν) (CapTickets101.marks q e ν) d b m)
    (h : Loops T) (B : CapFieldList101.Table T H r)
    (hr : Route ν (Marks q ν) e (moveRef s e)) (hs : delta D s)
    {n : ℕ} (hn : n≤D) (hz : p.1=zero)
    (ht : @Event (coeff T) (number T) P q r c n p₀ e p (shift s ν)) :
    Centered P B.frame.X ν (CapTickets101.lines q e ν) (CapTickets101.marks q e ν)
      c D p₀ (moveRef s p) := by
  let _ := number T
  have C := S.core
  have hm (p : Ref) : CapTickets101.marks q e (shift s ν) p →
      CapTickets101.marks q e ν (moveRef s p) :=
    ((center_local C.lim (line_shift C.lim q s) (mark_shift C.lim q s) hr).2 p).mp
  obtain ⟨hp,hv,hd⟩ := ht
  have hp' := hm _ hp
  have he : ID (CapTickets101.lines q e ν) (centerMap ν s e) :=
    ⟨C.carries (center_owns C.lim hv.2.1) hp',
      (center_spec C.lim (role_own (C.lim.shifted s) hv.2.1).1).2⟩
  obtain ⟨A,hA,hnr,z,hz',w,hw,hf,X,hX,hx,hclear⟩ := hd D hn
  let f : A → Ref := fun a => centerMap ν s a
  let J := Finset.univ.image f
  obtain ⟨hj,hbij⟩ := shifted_subset (e:=e) C hm hs hnr
    (fun a => by obtain ⟨u,hu,_⟩ := hx a; exact ⟨u,hu⟩)
  obtain ⟨R,hR⟩ := shifted_matrix T H S h B he hm (A:=Finset.univ) (X:=X) (E:=fun a : A => a.1)
    hw hf (fun a _ => hx a)
  have heq (i : Role) : f (z i)=corner ν (moveRef s p) i := by
    have h₁ := (hz' i).2.1
    apply vertex_unique C.lim _ (corner_spec C.lim (C.mark _ hp') _)
    exact ⟨(center_spec C.lim (role_own (C.lim.shifted s) h₁).1).2,
      center_here C.lim (hz' i).2⟩
  have hs' : (moveRef s p).1=s := by simp [moveRef,plus,hz,CapBits101.zero]
  refine ⟨hp',by rw [hs'];exact hs,J,hj,?_,?_,?_⟩
  · rw [←card_eq_bij hbij,Finset.card_univ,Fintype.card_coe]
    exact hA
  · intro i
    rw [←heq i]
    exact hbij.mapsTo (Finset.mem_univ _)
  intro l hl v hv
  exact (hR.clear_iff hbij (fun a _ => hX a) (fun _ => Finset.mem_univ _) heq).mp (hclear l hl v hv)

def Many {K : Type} [Field K] (P : ℕ → Place K → Prop) (X : Ref → Fin r → K)
    (ν : Code) (L M : Ref → Prop) :=
  ∃ c p₀ b : ℕ,0<c ∧ 0<p₀ ∧ 0<b ∧ ∃ᶠ D : ℕ in atTop, ∃ S : Finset Ref,
    D*D ≤ b*S.card ∧ ∀ a∈S,Centered P X ν L M c D p₀ a

theorem many (S : Sample ν (CapTickets101.lines q e ν) (CapTickets101.marks q e ν) d b m)
    (h : Loops T) (B : CapFieldList101.Table T H r)
    {n : ℕ} (hz : p.1=zero) (hc : 0<c) (h₀ : 0<p₀)
    (hr : Recur q e (@Event (coeff T) (number T) P q r c n p₀ e p) ν) :
    Many P B.frame.X ν (CapTickets101.lines q e ν) (CapTickets101.marks q e ν) := by
  let _ := number T
  obtain ⟨a,ha⟩ := hr
  refine ⟨c,p₀,4*(a+1),hc,h₀,by omega,?_⟩
  rw [frequently_atTop]
  intro N
  obtain ⟨i,hi,hi'⟩ := (ha.and_eventually (eventually_ge_atTop (N+n))).exists
  have hpow : i<2^i := Nat.lt_two_pow_self
  let D : ℕ := 2*2^i
  let W := links q e (Event P q r c n p₀ e p) ν (2^i)
  have hd : N≤D ∧ n≤D := by unfold D;omega
  refine ⟨D,hd.1,W.image (fun s => moveRef s p),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (CapDetector101.move_inj p)]
    calc
      D*D = 4*(2^i*2^i) := by unfold D;ring
      _ ≤ 4*(a*W.card) := Nat.mul_le_mul_left 4 hi
      _ = 4*a*W.card := by ring
      _ ≤ 4*(a+1)*W.card := Nat.mul_le_mul_right _ (by omega)
  intro u hu
  obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hc',hr'⟩ := Finset.mem_filter.mp hz'
  obtain ⟨hs,ht⟩ := CapReturn101.centers_mem.mp hc'
  exact redeem T H S h B hr' (CapEntry101.square_delta (le_refl _) hs) hd.2 hz ht

end
end CapTransferTape101

#print axioms CapTransferTape101.shifted_subset
#print axioms CapTransferTape101.redeem
#print axioms CapTransferTape101.many
