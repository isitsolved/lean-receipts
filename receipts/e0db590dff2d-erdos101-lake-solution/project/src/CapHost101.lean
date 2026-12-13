import CapTransferTape101

namespace CapHost101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101
  CapLinearTape101 CapFieldList101 CapFrameTape101 CapLattice101 CapRankTape101 CapDefects101 CapRoutes101 CapLinked101 CapFoot101 CapDensity101 CapTickets101
  CapTransferTape101 CapTapeSupply101 CapFieldSupply101 CapWide101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop}
  {q r d b D c p₀ m : ℕ} {k : IntermediateField ℚ G}


abbrev Family := (k : Fields) → ℕ → Place k.val → Prop
abbrev Index := Fields × ℕ × ℕ × ℕ × ℕ × Ref × Ref

def request (P : Family) (q : ℕ) : Index → Code → Prop
  | (k,r,c,m,p₀,e,p) => @Event k.val k.property (P k) q r c m p₀ e p

theorem request_meas (P : Family) (q : ℕ) (i : Index) : Measurable (request P q i) := by
  rcases i with ⟨k,r,c,m,p₀,e,p⟩
  let _ : NumberField k.val := k.property
  exact event_meas (P k) q r c m p₀ e p

def Host (F : Series V I ℝ) (P : Family) (d q : ℕ) :=
  ∃ (ν : Code) (L M : Ref → Prop) (m : ℕ) (k : Fields) (r : ℕ)
    (_T : Model F (observer F) ν L M) (B : Frame k.val ν L M r),
    Sample ν L M d (cost q) m ∧
      (CapEscape101.Joint ν L M d (ResidueTests (P k) B.X) →
        ActivePlaces (P k) → AlmostUnit (P k) → Many (P k) B.X ν L M)

theorem host (P : Family) (aff : Affine) (hs : Supply F (extra F) d q) :
    Host F P d q := by
  obtain ⟨ν,h,hc,hr⟩ := linked hs (request P q) (request_meas P q)
  obtain ⟨i,hi⟩ := h.original
  let p := CapRef101.point i
  let e := corner ν p .A
  let L := CapTickets101.lines q e ν
  let M := CapTickets101.marks q e ν
  have hv : Vertex ν p .A e := corner_spec h.limit hi.1 .A
  have hp : M p := (local_iff hi hv.2.1).mpr (.stay (h.limit.same_self (role_own h.limit hv.2.1).1))
  obtain ⟨m,S⟩ : ∃ m,Sample ν L M d (cost q) m := from_snapshot h e hp
  obtain ⟨H,he⟩ := paths S.core (show ID L e from ⟨S.core.carries hv.2.1 hp,hv.1⟩) S.connected
  obtain ⟨T⟩ := model h S.core S.generated
  have ht := loops h hc S.core (fun _ hp => hp.1) T
  obtain ⟨r,⟨B⟩⟩ := CapFieldList101.for_model T H S ht
  let k : Fields := ⟨coeff T,number T⟩
  refine ⟨ν,L,M,m,k,r,T,B.frame,S,?_⟩
  intro few ha hu
  let _ := number T
  obtain ⟨n,u,hel⟩ := frame_eligible aff S T B.frame few ha hu hp
  let c := CapEscape101.c d (cost q)
  have hpos : 0<c := by
    have hd : 0<d := by have := h.d_large;omega
    have hq := h.pos
    unfold c CapEscape101.c cost
    positivity
  have hi' := hel.weaken (le_refl _) (le_refl _) (le_refl _) (Nat.le_succ u)
  have hev := issued T H B S.core he hi' hp hv
  have hline : Lines q ν e := (S.core.carries hv.2.1 hp).1
  have hr' := hr (k,r,c,n,u+1,e,p) e hev hline
  exact many (P:=P k) T H S ht B (n:=n) (p:=p) rfl hpos (Nat.succ_pos u) hr'

theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length)
    (curves : Curves) (aff : Affine) :
    ∃ (F : Series V I ℝ) (d q : ℕ),∀ P : Family,Host F P d q := by
  obtain ⟨F,d,h⟩ := CapTapeSupply101.from_large hn ha hc hδ hδ' large curves aff
  obtain ⟨q,hq⟩ := h (extra F)
  exact ⟨F,d,q,fun P => host P aff hq⟩

end
end CapHost101

#print axioms CapHost101.request_meas
#print axioms CapHost101.host
#print axioms CapHost101.from_large
