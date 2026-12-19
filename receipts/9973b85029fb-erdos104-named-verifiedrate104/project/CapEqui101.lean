import CapCompact101
import CapCover101

/-!
# Signed subsequential compactness without bounded variation

Use the full level-k cover in the finite cell discrepancy inequality.
-/

namespace CapEqui101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapIdent101 CapOrder101 CapBuffer101 CapSequential101 CapPick101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b η δ ρ τ A : R} {μ Z : State R} {c : R×R}
  {D m m₀ : Nat} {S : Nat → Batch V I R η A D m m₀}


open CapCompact101 CapBoxArea101 CapCellMean101 CapDiscrepancy101
  CapCover101 CapStrip101 CapRows101
variable {C B : R} {f : Fn R} {k : Nat} {P : Batch V I R η A D m m₀}

theorem rows_length (k : Nat) (a : Tag) : (rows k a).length=4^k := by
  induction k generalizing a with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows,Nat.pow_succ]
    simp only [children,digits,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.length_append,List.length_nil,ih]
    omega

theorem small_signal (ha : Accumulates R) (hm : Law μ)
    (hs : Scaled P) (ht : Tiny P.scale k) (hf : Lip C f)
    (hB : C≤B) (hx : ∀ x y, CapApproach101.unit x y → Box (B*step R k) (f x y)) :
    cnt R (3^k)*(signal P μ f*signal P μ f) ≤ 36*B*B := by
  have hc : (choose (rows k P.root) (fun _ => True)).length ≤ (2^k)*(2^k) := by
    have := (sub_choose (rows k P.root) (fun _ => True)).length_le
    rw [rows_length] at this
    rw [←Nat.mul_pow]
    exact this
  have hu (a : Tag) (h : a ∈ rows k P.root) (_ : True) :=
    tested hm P.p h hf (OrderedRing.mul_le_mul_of_nonneg_right hB
      (show 0≤step R k by have := step_pos R k;grind))
      (fun z hz => hx _ _
        (CapCollar101.norm_closed (tile_pos P.p.gauge.pos 0 P.root)
          ((CapRows101.nest h).1.closed P.p.gauge.pos hz)))
  have hh := scaled ha hs ht (fun _ => True) hc hu
    (fun _ _ hn => False.elim (hn trivial)) (norm_signal hm P k hf)
  have he := congrArg (fun t => t*t*(B*B)) (two_id (R:=R) k)
  grind

theorem bound (ha : Accumulates R) (hm : Law μ) (hs : ∀ n, Scaled (S n))
    (ht : Tends (fun n => (S n).scale) 0) (hf : Lip C f) :
    Bounded (fun n => corrected S μ n f) := by
  obtain ⟨N,hN⟩ := eventually_tiny ht 0
  let B := C+1+f 0 0*f 0 0
  have hb : C≤B := by have := sq_nonneg (f 0 0);unfold B;grind
  refine ⟨6*B,N,?_⟩
  intro n hn
  have hh := small_signal ha hm (hs n) (hN n hn) hf hb (by
    intro x y h
    have hu : B*step R 0=B := by change B*1=B;grind
    rw [hu]
    exact unit_bound hf _ _ h)
  rw [Nat.pow_zero,cnt_succ,cnt_zero] at hh
  change Box (6*B) (signal (S n) μ f)
  apply box_of_sq (by have := hf.1;grind)
  grind

theorem equi (ha : Accumulates R) (hm : Law μ) (hs : ∀ n, Scaled (S n))
    (ht : Tends (fun n => (S n).scale) 0) : Equi (corrected S μ) := by
  intro C hC e he
  let B := 1+C+(1+(-1)*(-1))*C
  have hb : 0<B := by unfold B;grind
  obtain ⟨k,hk⟩ := geometric ha (36*B*B) (OrderedRing.mul_pos he he)
  obtain ⟨N,hN⟩ := eventually_tiny ht k
  refine ⟨B*step R k,OrderedRing.mul_pos hb (step_pos R k),N,?_⟩
  intro n hn f g hf hg hfg
  let u := fun x y => f x y+(-1)*g x y
  have hu := hf.add (hg.scale (-1))
  have hv : ∀ x y, CapApproach101.unit x y → Box (B*step R k) (u x y) := by
    intro x y h
    have := hfg x y h
    unfold u
    unfold Box at *
    grind
  have hz : Box e (signal (S n) μ u) := by
    have hh := small_signal ha hm (hs n) (hN n hn) hu (by unfold B;grind) hv
    have h₁ := hk k (Nat.le_refl _)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (count_pow_one (R:=R) k)
      (by have := sq_nonneg B;grind : 0≤36*B*B)
    apply box_of_sq (by grind)
    apply le_mul_cancel (cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by omega : 0<3)))
    grind
  change Box e (corrected S μ n (fun x y => f x y+(-1)*g x y)) at hz
  have alg := CapFollows101.corrected_alg (S:=S) hm.alg n
  rw [alg.add hf (hg.scale (-1)),alg.scale hg] at hz
  unfold Box at *
  grind

theorem signed (ha : Accumulates R) (hc : Complete R) (hm : Law μ)
    (hs : ∀ n, Scaled (S n)) (ht : Tends (fun n => (S n).scale) 0) :
    ∃ φ Z, After φ ∧ Follows (corrected (fun n => S (φ n)) μ) Z :=
  compact ha hc (equi ha hm hs ht) (fun _ _ => bound ha hm hs ht)

/-- First-child coercivity without any convergence assumption on positions,
angles, weights or test evaluations. -/
theorem first (ha : Accumulates R) (hc : Complete R) (hm : Law μ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (ht : Tends (fun n => (S n).scale) 0)
    (hx : ∀ n, Scaled (S n)) :
    ∃ N, ∀ n, N ≤ n → 8*swing (counts (S n).p) (S n).root ≤ (S n).L (S n).root := by
  apply Classical.byContradiction
  intro h
  have h₀ (N : Nat) : ∃ n, N ≤ n ∧
      ¬8*swing (counts (S n).p) (S n).root ≤ (S n).L (S n).root := by
    apply Classical.byContradiction
    intro h'
    exact h ⟨N,fun n hn => Classical.byContradiction (fun h'' => h' ⟨n,hn,h''⟩)⟩
  obtain ⟨ψ,hψ⟩ := Classical.axiomOfChoice h₀
  have hy : After ψ := fun n => (hψ n).1
  obtain ⟨φ,Z,hφ,hz⟩ := signed (S:=fun n => S (ψ n)) ha hc hm
    (fun _ => hx _) (reindex ht hy)
  obtain ⟨N,hN⟩ := CapGerm101.first (S:=fun n => S (ψ (φ n))) ha hc hm hτ
    (fun n => hf _) (reindex hg (hy.comp hφ)) hz (reindex ht (hy.comp hφ))
    (fun _ => hx _)
  exact (hψ (φ N)).2 (hN N (Nat.le_refl _))

end CapEqui101

#print axioms CapEqui101.small_signal
#print axioms CapEqui101.bound
#print axioms CapEqui101.equi
#print axioms CapEqui101.signed
#print axioms CapEqui101.first
