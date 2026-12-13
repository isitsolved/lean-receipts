import CapProtectCurve101

/- Minimize maximum height *with* rank tests. The reinsertion
estimate therefore applies to the same full Veronese test class
that will be transferred from a real-backed witness. -/
namespace CapProtect101
open Lean.Grind Classical CapVal101 CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Field F]
  {v : ω → Place F} {V S : List α} {X : α → XYZ → F}
  {E G : List (Quad α)} {σ f : α → F} {s : List Nat} {U : α → Nat → F} {π : XYZ → Nat → F}
  {J K B C T H M D L : Nat}

def Shield (d : Divisors v) (D : Nat) (V : List α) (E : List (Quad α))
    (X : α → XYZ → F) (H : Nat) :=
  ∀ (Y : α → XYZ → F) (σ : α → F), (∀ i ∈ V, σ i ≠ 0) →
    Preserves V X Y → Keeps D V X Y → (∀ j, Solution X E σ (fun i => Y i j)) →
    ∀ L, (∀ i ∈ V, pointHeight d V Y i ≤ L) → H ≤ L

theorem shield_reinsert [IsCharP F 0] (d : Divisors v) (u : DistinctPoints V X)
    (minimal : Shield d D V E X H) (hs : ∀ i ∈ S, i ∈ V)
    (restore : Backed V S E X) (hn : ∀ i ∈ V, σ i ≠ 0)
    (basis : ∀ k ∈ s, Solution X E σ (fun i => U i k))
    (span : ∀ i ∈ V, ∀ j, X i j = σ i * Project s π U i j)
    (low : ∀ i ∈ S, ∀ k ∈ s, sizeH d (U i k) ≤ L) :
    H ≤ 12 * (s.length * L) := by
  obtain ⟨φ,hφ,hk,hp⟩ := protected_projection d D V s π U
  have h := (preserves_scaled span).trans hp
  have sol := project_solution basis φ
  have re := backed_reinsert hs restore h hn sol
  exact minimal _ σ hn h ((Keeps.scale span D).trans hk) sol _ (homogeneous_reinsert d (h.distinct u) hs re
    (π:=φ) (U:=U) (fun _ _ _ => rfl) hφ low)


theorem shield_exists (d : Divisors v) (D : Nat) (X : α → XYZ → F)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) :
    ∃ Y H, Refines V E X Y ∧ Keeps D V X Y ∧ (∀ i ∈ V, pointHeight d V Y i ≤ H) ∧ Shield d D V E Y H := by
  let p := fun H => ∃ Y, Refines V E X Y ∧ Keeps D V X Y ∧ (∀ i ∈ V, pointHeight d V Y i ≤ H)
  have hex : ∃ n, p n :=
    ⟨mass V (pointHeight d V X),X,Refines.refl V E X,Keeps.refl D V X,fun _ hi => mass_elem hi _⟩
  obtain ⟨H,⟨Y,hy,hkeep,hh⟩,hm⟩ := leastNat101 hex
  refine ⟨Y,H,hy,hkeep,hh,?_⟩
  intro Z τ ht hpres hkept hsol L hl
  exact hm L ⟨Z,Refines.trans hp hv hy ⟨hpres,τ,ht,hsol⟩,hkeep.trans hkept,hl⟩

theorem frame_to_shield [IsCharP F 0] (d : Divisors v) (u : DistinctPoints V X)
    (minimal : Shield d D V E X H) (hs : ∀ i ∈ S, i ∈ V)
    (restore : Backed V S E X) (ext : Extends X E S G)
    (hn : ∀ i, σ i ≠ 0) (h : LowFrame d X S G σ B L) :
    H ≤ 12*(B*L) := by
  obtain ⟨s,U,hs',sol,span,low⟩ := h
  obtain ⟨W,full,he⟩ := extend_frame ext hn sol
  obtain ⟨π,hπ⟩ := spanning_coordinates hn span restore full he
  have hW : ∀ i ∈ S, ∀ k ∈ s, sizeH d (W i k) ≤ L := by
    intro i hi k hk; rw [he i hi k hk]; exact low i hi k hk
  exact Nat.le_trans (shield_reinsert d u minimal hs restore (fun i _ => hn i) full hπ hW)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hs'))


theorem shield_transfer [IsCharP F 0] (d : Divisors v)
    (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (nv : V.Nodup) (nd : E.Nodup) (uq : UniquePairs E) (ne : 0<E.length)
    (core : StableCore V E X K J) (ix : BasisIX d α J B C)
    (minimal : Shield d D V E X H) :
    E.length*H ≤ transferCost K J B C * (E.length + aggregate d V X E) := by
  obtain ⟨T,Z,hz,hbudget,hmean,hsmall⟩ := marked_cut d V X nd ne K
  obtain ⟨S,G,hs,hg,hoff,hv,hdeg,hback,hext⟩ := core Z hz hbudget
  obtain ⟨σ,hn,hgain⟩ := marked_gauge d g hc nd uq hg (fun _ h => hs.subset h) hv hdeg
    (fun e he => hsmall e (hg.subset he) (hoff e he))
  have u : DistinctPoints S X :=
    ⟨fun i hi => g.points.nz i (hs.subset hi),
     fun i hi j hj => g.points.distinct i (hs.subset hi) j (hs.subset hj)⟩
  have g' : GeometryGraph S G X := ⟨u,fun _ he => g.properE _ (hg.subset he),hv⟩
  have col : CollinearRows X G := fun _ he => hc _ (hg.subset he)
  have uq' : UniquePairs G := fun _ he _ hf => uq _ (hg.subset he) _ (hg.subset hf)
  have fr := ix X S G g' col (nv.sublist hs) (nd.sublist hg) uq' hdeg σ hn _ hgain
  exact transfer_estimate hmean
    (frame_to_shield d g.points minimal (fun _ h => hs.subset h) hback hext hn fr)




theorem survivor_ratio (h : FrameGraph S G X) (hl : 0<L)
    (dense : V.length^2≤M*E.length) (loss : 2*L*(E.length-G.length)≤E.length) :
    V.length^2≤2*M*S.length^2 := by
  have ht := Nat.mul_le_mul_right (E.length-G.length) (show 2≤2*L by omega)
  have he : E.length≤2*G.length := by omega
  have hg := count_marks h
  have h₁ := Nat.mul_le_mul_left M he
  have h₂ := Nat.mul_le_mul_left (2*M) hg
  grind

theorem crop (h : FrameGraph S G X) (sub : G.Sublist E) (hM : 0<M) (hD : 0<D)
    (ratio : V.length^2≤2*M*S.length^2) (bound : CurveBound V X E (2*M*D)) :
    CurveBound S X G D := by
  intro n hn hd c hc
  have hm : 0<2*M := by omega
  have hy := Nat.le_trans hd (Nat.le_mul_of_pos_left D hm)
  have he := bound n hn hy c hc
  have hf := Nat.le_trans (mass_subset h.nd (fun _ he => sub.subset he)
    (fun e => tick (doubleZero (fun i => poly101 n c (X i)=0) e))) he
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.mul_pos hm hD))] at hf
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos hD)]
  have h₁ : 2*M≤(2*M)^5 := by
    have := Nat.pow_le_pow_right hm (show 1≤5 by decide)
    simpa using this
  have hg : (2*M)*(D^5)≤(2*M*D)^5 := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ h₁
  apply Nat.le_of_mul_le_mul_left _ hm
  have hp := Nat.mul_le_mul_left (pop G (doubleZero (fun i => poly101 n c (X i)=0))) hg
  rw [show 2*M*(pop G (doubleZero (fun i => poly101 n c (X i)=0))*D^5)=
    pop G (doubleZero (fun i => poly101 n c (X i)=0))*(2*M*D^5) by grind]
  exact Nat.le_trans hp (Nat.le_trans hf ratio)

end
end CapProtect101
#print axioms CapProtect101.shield_exists
#print axioms CapProtect101.shield_transfer
#print axioms CapProtect101.survivor_ratio
#print axioms CapProtect101.crop
