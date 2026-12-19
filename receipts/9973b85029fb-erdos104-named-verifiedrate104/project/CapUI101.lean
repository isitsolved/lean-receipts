import CapFuture101

/-!
# Three local inequalities suffice for uniform pixel tails

The analytic inequalities C1, C2 and startup are explicit hypotheses of
this module. All remaining counts, angular energies, discounts, root
selection and deterministic descendants are those of the earlier
actual finite realisations.
-/
namespace CapUI101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A τ C κ b W f : R}
  {D d m₀ m k : Nat} {v : View V I R η A D d m₀} {p : Prepared v}
  {a root : Tag} {L G : Tag → R}

def Full (p : Prepared v) (τ : R) (a : Tag) :=
  ∀ i j, Before i j → τ ≤ part η v.z v.X i j (tileAtoms p a)

theorem root_fraction (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (hD : 0 < D) (hd : 0 < d) :
    ∃ τ : R, 0 < τ ∧ ∀ (i j : Nat), 0 < i → i ≤ 3072*D*d*j →
      2*τ ≤ cnt R j/cnt R i := by
  let c := cnt R (3072*D*d)
  have hc : 0 < c := cnt_pos (R := R) (Nat.mul_pos (by omega) hd)
  let τ := 1/(2*c)
  have he : τ*(2*c)=1 := Field.div_mul_cancel (by grind)
  have hτ : 0 < τ := by
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : τ ≤ 0) (by grind : 0 ≤ c)
    grind
  refine ⟨τ,hτ,?_⟩
  intro i j hi hj
  have h₁ := cnt_mono (R := R) hj
  rw [cnt_mul] at h₁
  change cnt R i ≤ c*cnt R j at h₁
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (by grind : 0 ≤ τ)
  have h₃ := congrArg (fun a => a*cnt R j) he
  have h₄ := cnt_pos (R := R) hi
  have h₅ := Field.div_mul_cancel (x := cnt R j) (by grind : cnt R i ≠ 0)
  exact le_mul_cancel h₄ (by grind)

theorem full_root {e : Entry V I R} (he : p.Admissible m e) (hh : 0 < p.H e.2)
    (ht : ∀ i j : Nat, 0 < i → i ≤ 3072*D*d*j → 2*τ ≤ cnt R j/cnt R i) :
    Full p (2*τ) e.2 :=
  fun i j hb => ht _ _ hh (he.bounds.six i j hb).2.2

theorem remains_full (hτ : 0 < τ) (hf : Full p (2*τ) root)
    (ho : offset p root a < τ*τ*counts p a) :
    Full p τ a := by
  intro i j hb
  have hr := hf i j hb
  have hj := mass_jump p.mesh η v.z hb (tileAtoms p root) (tileAtoms p a)
  let x := part η v.z v.X i j (tileAtoms p a)
  let y := part η v.z v.X i j (tileAtoms p root)
  change (x-y)*(x-y) ≤ _ at hj
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hj ((counts_conserved p).1 a)
  change counts p a*((x-y)*(x-y)) ≤ offset p root a at h₁
  change τ ≤ x
  change 2*τ ≤ y at hr
  apply Classical.byContradiction
  intro hn
  have h₂ := mul_le (by grind : 0 ≤ τ) (by grind : 0 ≤ τ)
    (by grind : τ ≤ y-x) (by grind : τ ≤ y-x)
  have := OrderedRing.mul_le_mul_of_nonneg_left h₂ ((counts_conserved p).1 a)
  grind

/-- These are the only geometry/rigidity hypotheses of the deterministic
tail proof. L and G are the unnormalized discounted futures. -/
structure Local (p : Prepared v) (root : Tag) (L G : Tag → R) (τ C κ b : R) : Prop where
  start : G root ≤ 3*b*counts p root → L root ≤ κ*counts p root
  first : ∀ a, Nest root a → 0 < counts p a → Full p τ a → L a ≤ κ*counts p a →
    8*swing (counts p) a ≤ L a+8*C*G a
  propagate : ∀ a, Nest root a → 0 < counts p a → Full p τ a → L a ≤ κ*counts p a →
    G a ≤ 3*b*counts p a → ∀ c ∈ children a, L c ≤ κ*counts p c

def M (C : R) := 3+432*C
noncomputable def pot (p : Prepared v) (L G : Tag → R) (C : R) (a : Tag) :=
  (3/4)*L a+6*C*G a+8*C*tileScore p a

theorem pot_bound (hs : Futures (counts p) p.E (tileScore p) L G) (hc : 0 ≤ C) (a : Tag) :
    0 ≤ pot p L G C a ∧ pot p L G C a ≤ M C * counts p a := by
  obtain ⟨h₁,h₂⟩ := hs.posBound a
  obtain ⟨h₃,h₄⟩ := hs.angBound a
  have h₅ := OrderedRing.mul_nonneg hc h₃
  have h₆ := OrderedRing.mul_nonneg hc (hs.pos a)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_left h₄ hc
  have h₈ := congrArg (fun z => z*L a) (quarter (R := R))
  unfold pot M
  grind

theorem pot_step (hs : Futures (counts p) p.E (tileScore p) L G)
    (hi : 8*swing (counts p) a ≤ L a+8*C*G a) :
    pot p L G C a+swing (counts p) a ≤ mass (children a) (pot p L G C) := by
  have h₁ := hs.posRec a
  have h₂ := congrArg (fun z => C*z) (hs.angRec a)
  have h₃ := congrArg (fun z => C*z) (hs.split a)
  have h₄ := congrArg (fun z => z*L a) (quarter (R := R))
  have h₅ := congrArg (fun z => z*follow L a) (quarter (R := R))
  unfold follow at *
  unfold pot
  rw [mass_add,mass_add,mass_mul,mass_mul,mass_mul]
  grind

noncomputable def bad (p : Prepared v) (root : Tag) (W : R) (k : Nat) (a : Tag) :=
  W*(offset p root a+high p k a)

theorem bad_step (hw : 0 < W) (hx : k ≤ p.H a) (root : Tag) :
    mass (children a) (bad p root W k) ≤ bad p root W k a := by
  have h₁ := offset_split p root a
  have h₂ := high_split p hx
  unfold follow at *
  unfold bad
  rw [mass_mul,mass_add]
  exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)

theorem scale_choice (hx : 0 < τ) (hb : 0 < b) :
    ∃ W : R, 0 < W ∧ 1 ≤ W*(τ*τ) ∧ 1 ≤ W*b := by
  have h₁ := OrderedRing.mul_pos hx hx
  have h₂ := Field.mul_inv_cancel (by grind : τ*τ ≠ 0)
  have h₃ := Field.mul_inv_cancel (by grind : b ≠ 0)
  have h₄ : 0 < (τ*τ)⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : (τ*τ)⁻¹ ≤ 0)
      (by grind : 0 ≤ τ*τ)
    grind
  have h₅ : 0 < b⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : b⁻¹ ≤ 0) (by grind : 0 ≤ b)
    grind
  have := OrderedRing.mul_pos h₁ h₅
  have := OrderedRing.mul_pos hb h₄
  exact ⟨(τ*τ)⁻¹+b⁻¹,by grind,by grind,by grind⟩

theorem bad_low (hw : 0 < W) (ht : 1 ≤ W*(τ*τ)) (hb : 1 ≤ W*b)
    (hm : bad p root W k a < counts p a) :
    offset p root a < τ*τ*counts p a ∧ high p k a < b*counts p a := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right ht ((counts_conserved p).1 a)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hb ((counts_conserved p).1 a)
  have hw' : 0 ≤ W := by grind
  have h₃ := OrderedRing.mul_nonneg hw' (offset_nonneg p root a)
  have h₄ := OrderedRing.mul_nonneg hw' (high_positive p k a)
  unfold bad at hm
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : τ*τ*counts p a ≤ offset p root a) hw'
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : b*counts p a ≤ high p k a) hw'
    grind

structure Params (τ C κ b W f : R) : Prop where
  tau : 0 < τ
  constant : 0 ≤ C
  small : 0 < κ
  angle : 0 < b
  multiplier : 0 < W
  paysTau : 1 ≤ W*(τ*τ)
  paysAngle : 1 ≤ W*b
  expose : Expose b f

def Good (p : Prepared v) (root : Tag) (κ : R) (L : Tag → R) (a : Tag) :=
  Nest root a ∧ L a ≤ κ*counts p a

variable {K : R}

theorem build_control (hp : Params τ C κ b W f)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (hl : Local p root L G τ C κ b) (hf : Full p (2*τ) root)
    (hk : cnt R k ≤ K) (hbig : f*cnt R k ≤ b*K) :
    Control (counts p) K (M C) (Good p root κ L) (pot p L G C) (bad p root W k) := by
  have hn := cnt_nonneg (R := R) k
  have hb := hp.angle
  have hw := hp.multiplier
  refine ⟨hs.conserved,by grind,?_,?_⟩
  · intro a _
    have h₁ := offset_nonneg p root a
    have h₂ := high_positive p k a
    exact ⟨OrderedRing.mul_nonneg (by grind) (by grind),pot_bound hs hp.constant a⟩
  · intro a ha hx hbad
    have hm : k ≤ p.H a := nat_le (R := R)
      (show cnt R k ≤ counts p a by grind)
    obtain ⟨ho,hh⟩ := bad_low hw hp.paysTau hp.paysAngle hbad
    have hfull := remains_full hp.tau hf ho
    have hg : G a ≤ 3*b*counts p a := by
      have he := hp.expose p hs k a
      have ht := OrderedRing.mul_le_mul_of_nonneg_left
        (by grind : K ≤ counts p a) (by grind : 0 ≤ b)
      grind
    have hv : 0 < counts p a := by grind
    have h₁ := hl.first a ha.1 hv hfull ha.2
    have h₂ := hl.propagate a ha.1 hv hfull ha.2 hg
    exact ⟨fun c hc => ⟨nest_trans ha.1 (children_nest hc),h₂ c hc⟩,
      bad_step hw hm root,pot_step hs h₁⟩

theorem finite_tail (hp : Params τ C κ b W f)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (hl : Local p root L G τ C κ b) (hf : Full p (2*τ) root)
    (hk : cnt R k ≤ K) (hbig : f*cnt R k ≤ b*K)
    {q j n : Nat} (hj : 0 < j) (hsiz : 2*cnt R q*(4+16*M C) ≤ cnt R j)
    (hc : CapBarrier101.cutoff R j ≤ K)
    (hhigh : (2*cnt R q+1)*W*high p k root ≤ counts p root)
    (hend : counts p root ≤ 4*cnt R (4^n)) :
    cnt R q*heavy (counts p) K n root ≤ counts p root := by
  have h₀ := (counts_conserved p).1 root
  by_cases h : counts p root ≤ K
  · rw [heavy_low hs.conserved h]
    grind
  have hh : 0 < counts p root := by have := cnt_nonneg (R := R) k; grind
  have h₁ := OrderedRing.mul_nonneg (by have := hp.multiplier; grind : 0 ≤ W)
    (high_positive p k root)
  have h₂ := OrderedRing.mul_nonneg (cnt_nonneg (R := R) q) h₁
  have h₃ : 2*cnt R q*bad p root W k root ≤ counts p root := by
    rw [bad,offset_start]; grind
  have h₄ : high p k root ≤ b*counts p root := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hp.paysAngle (high_positive p k root)
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : W*high p k root ≤ counts p root) (by have := hp.angle;grind : 0 ≤ b)
    grind
  have h₅ := hp.expose p hs k root
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : K ≤ counts p root) (by have := hp.angle; grind : 0 ≤ b)
  have hgood : Good p root κ L root := ⟨⟨rfl,[],by simp⟩,hl.start (by grind)⟩
  exact (build_control hp hs hl hf hk hbig).small j n q hc hgood hh hend hj hsiz h₃

def rows : Nat → Tag → List Tag
  | 0, a => [a]
  | n+1, a => (children a).flatMap (rows n)

noncomputable def contribution (p : Prepared v) (K : Nat) (a : Tag) : Nat :=
  if K < p.H a then p.H a else 0

noncomputable def overload (p : Prepared v) (K n : Nat) (root : Tag) : Nat :=
  ((rows n root).map (contribution p K)).sum

theorem count_event (p : Prepared v) (K n : Nat) (a : Tag) :
    cnt R (overload p K n a)=heavy (counts p) (cnt R K) n a := by
  unfold overload
  rw [← mass_cnt]
  induction n generalizing a with
  | zero =>
    rw [rows,mass_cons,mass_nil,heavy,contribution]
    unfold counts
    split
    · rename_i hh
      have hs : cnt R K < cnt R (p.H a) := by
        apply Classical.byContradiction
        intro hn
        have := nat_le (by grind : cnt R (p.H a) ≤ cnt R K)
        omega
      rw [mask_true hs]
      grind
    · rename_i hh
      have hs := cnt_mono (R := R) (show p.H a ≤ K by omega)
      rw [mask_false (by grind : ¬cnt R K < cnt R (p.H a)),cnt_zero]
      grind
  | succ n ih =>
    rw [rows,flat_mass,heavy]
    exact mass_congr _ (fun b _ => ih b)

theorem pick_threshold (ha : Accumulates R) (hp : Params τ C κ b W f) (q k : Nat) :
    ∃ j K : Nat, 0 < j ∧ 2*cnt R q*(4+16*M C) ≤ cnt R j ∧
      cnt R k ≤ cnt R K ∧ f*cnt R k ≤ b*cnt R K ∧ CapBarrier101.cutoff R j ≤ cnt R K := by
  obtain ⟨j,hj⟩ := exists_upper ha (2*cnt R q*(4+16*M C))
  obtain ⟨a,ha'⟩ := exists_upper ha (f*cnt R k/b)
  obtain ⟨c,hc⟩ := exists_upper ha (CapBarrier101.cutoff R (j+1))
  let K := k+a+c
  have h₁ := cnt_mono (R := R) (by unfold K;omega : a ≤ K)
  have h₂ := cnt_mono (R := R) (by unfold K;omega : c ≤ K)
  have h₃ := hp.angle
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : f*cnt R k/b ≤ cnt R K) (by grind : 0 ≤ b)
  have h₅ := Field.div_mul_cancel (x := f*cnt R k) (by grind : b ≠ 0)
  exact ⟨j+1,K,by omega,by rw [cnt_succ]; grind,
    cnt_mono (by unfold K; omega),by grind,by grind⟩

/-- Uniform analytic input, still to be proved: constants for all
genuine tagged packets sharing these fixed chart and density parameters.
This version needs no limiting angular frame and no convergence premise. -/
def Analytic (V I : Type) (η A : R) (D d m₀ : Nat) :=
  ∀ τ : R, 0 < τ →
    ∃ C κ b : R, 0 ≤ C ∧ 0 < κ ∧ 0 < b ∧
      ∀ {v : View V I R η A D d m₀} (p : Prepared v) (m : Nat) (e : Entry V I R),
        p.Admissible m e → 0 < p.H e.2 → Full p (2*τ) e.2 →
        ∀ L G, Futures (counts p) p.E (tileScore p) L G → Local p e.2 L G τ C κ b

def UI (seq : Nat → Instance V I R η A D d m₀)
    (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)) :=
  ∀ q : Nat, ∃ K : Nat, ∀ r n : Nat, (roots r).occ ≤ 4*4^n →
    q*overload (seq (idx r)).prep K n (roots r).tag.2 ≤ (roots r).occ

theorem real_to_pixels (ha : Accumulates R) (hD : 0 < D) (hd : 0 < d)
    {seq : Nat → Instance V I R η A D d m₀} {idx : Nat → Nat} {roots : Nat → Root (Entry V I R)}
    (hr : RealTail seq idx roots) (han : Analytic V I η A D d m₀) :
    UI seq idx roots := by
  obtain ⟨τ,hτ,ht⟩ := root_fraction R hD hd
  obtain ⟨C,κ,b,hc,hκ,hb,hlocal⟩ := han _ hτ
  obtain ⟨W,hw,htw,hbw⟩ := scale_choice hτ hb
  obtain ⟨f,_,hex⟩ := expose_uniform ha hb
  have hp : Params τ C κ b W f := ⟨hτ,hc,hκ,hb,hw,htw,hbw,hex⟩
  intro q
  obtain ⟨q',hq⟩ := exists_upper ha ((2*cnt R q+1)*W)
  obtain ⟨k,hk⟩ := hr.tail q'
  obtain ⟨j,K,hj,hsiz,hle,hbig,hcut⟩ := pick_threshold ha hp q k
  refine ⟨K,?_⟩
  intro r n hn
  let p := (seq (idx r)).prep
  let e := (roots r).tag
  have he : p.Admissible (stage D d m₀ r) e := (hr.exactRoot r).1
  have hocc : (roots r).occ=p.H e.2 := congrArg Root.occ (hr.exactRoot r).2
  have hh : 0 < p.H e.2 := by rw [← hocc]; have := hr.grows r; omega
  have hfull := full_root he hh ht
  obtain ⟨L,G,hs⟩ := actual_futures p ha
  have hl := hlocal p _ e he hh hfull L G hs
  have hhigh : (2*cnt R q+1)*W*high p k e.2 ≤ counts p e.2 := by
    have h₁ : cnt R q'*high p k e.2 ≤ cnt R (roots r).occ := hk r k (Nat.le_refl k)
    rw [hocc] at h₁
    exact Std.IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right hq (high_positive p k e.2)) h₁
  have hend : counts p e.2 ≤ 4*cnt R (4^n) := by
    have h₁ := cnt_mono (R := R) hn
    have h₄ : cnt R 4=4 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero];grind
    rw [hocc,cnt_mul,h₄] at h₁
    exact h₁
  have hv := finite_tail hp hs hl hfull hle hbig hj hsiz hcut hhigh hend
  apply nat_le (R := R)
  rw [hocc,cnt_mul,count_event]
  exact hv

/-- Remaining uniformity in the analytic statement: choose A after η
and before the packet parameters. -/
def LocalRigidity (V I R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] :=
  ∀ (η : R) (D : Nat), 0 < η → 0 < D →
    ∃ A : R, 48 ≤ A ∧ ∀ d m₀ : Nat, 0 < d → 16 ≤ m₀ → Analytic V I η A D d m₀

theorem conditional_pixels (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length)
    (hrig : LocalRigidity V I R) :
    ∃ (η A : R) (D d m₀ : Nat) (Z : List R) (seq : Nat → Instance V I R η A D d m₀)
      (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)),
      0 < η ∧ 48 ≤ A ∧ 0 < D ∧ 0 < d ∧ 16 ≤ m₀ ∧
      (∀ n, n ≤ (seq n).view.input.s.length ∧ (seq n).view.z.InList Z) ∧
      RealTail seq idx roots ∧ UI seq idx roots := by
  obtain ⟨η,D,Z,hη,hD,h⟩ := from_raw hn ha hδ hδ' large
  obtain ⟨A,hA,hunif⟩ := hrig _ _ hη hD
  obtain ⟨d,m₀,seq,idx,roots,hd,hm,hsize,ht⟩ := h _ hA
  exact ⟨η,A,D,d,m₀,Z,seq,idx,roots,hη,hA,hD,hd,hm,hsize,ht,
    real_to_pixels ha hD hd ht (hunif _ _ hd hm)⟩

end CapUI101

#print axioms CapUI101.root_fraction
#print axioms CapUI101.full_root
#print axioms CapUI101.remains_full
#print axioms CapUI101.pot_bound
#print axioms CapUI101.pot_step
#print axioms CapUI101.scale_choice
#print axioms CapUI101.bad_low
#print axioms CapUI101.build_control
#print axioms CapUI101.finite_tail
#print axioms CapUI101.count_event
#print axioms CapUI101.pick_threshold
#print axioms CapUI101.real_to_pixels
#print axioms CapUI101.conditional_pixels
