import Recursion
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Rows
open Finset Wheel
variable {p : ℕ} [Fact p.Prime]

section
variable {n : ℕ} [NeZero n] {k r : ℕ}
def Mask (s : Finset (ZMod n)) : BW n := fun i => decide (i ∈ s)
def sites (x : BW n) := univ.filter (fun i => x i = true)
@[simp] theorem toMask (x : BW n) : Mask (sites x) = x := by
  funext i; simp [Mask,sites]
@[simp] theorem toSites (s : Finset (ZMod n)) : sites (Mask s) = s := by
  ext i; simp [Mask,sites]
theorem mask_wt (s : Finset (ZMod n)) : wt (Mask s) = s.card := by
  have v : ∀ i, (Mask s i).toNat = if i ∈ s then 1 else 0 := by
    intro i; by_cases h : i ∈ s <;> simp [Mask,h]
  simp_rw [wt, v]
  rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
theorem mask_res (s : Finset (ZMod n)) : res (Mask s) = ∑ i ∈ s, i := by
  have v : ∀ i, i*((Mask s i).toNat : ZMod n) = if i ∈ s then i else 0 := by
    intro i; by_cases h : i ∈ s <;> simp [Mask,h]
  simp_rw [res,v]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

abbrev Subsets (n k r : ℕ) [NeZero n] :=
  {s : Finset (ZMod n) // s.card=k ∧ (∑ i ∈ s,i)=(r : ZMod n)}
def subsetsEquiv (n k r : ℕ) [NeZero n] : Subsets n k r ≃ Source n k r where
  toFun s := ⟨Mask s.val, (mask_wt s.val).trans s.property.1,(mask_res s.val).trans s.property.2⟩
  invFun x := ⟨sites x.val, by rw [← mask_wt,toMask,x.property.1],
    by rw [← mask_res,toMask,x.property.2]⟩
  left_inv s := Subtype.ext (toSites _)
  right_inv x := Subtype.ext (toMask _)

def orbit (x : BW n) : Set (BW n) := {y | ∃ t : ZMod n, (fun i => x (t+i)) = y}
theorem orbit_eq {x y : BW n} : orbit x = orbit y ↔ Cyc x y := by
  constructor
  · intro h
    have e : y ∈ orbit y := cyc_refl _
    rw [← h] at e
    exact e
  · intro h
    exact Set.ext fun _ => ⟨h.symm.trans,h.trans⟩

abbrev Necklaces (n k r : ℕ) [NeZero n] :=
  {O : Set (BW n) // ∃ x : BW n, O = orbit x ∧ wt x = k ∧ r ≡ k.choose 2 [MOD copies x]}
theorem necklace_condition (x : BW n) (k r : ℕ) :
    (∃ y, orbit x = orbit y ∧ wt y = k ∧ r ≡ k.choose 2 [MOD copies y]) ↔
      wt x = k ∧ r ≡ k.choose 2 [MOD copies x] := by
  constructor
  · rintro ⟨y,h,hy,hc⟩
    have t := orbit_eq.mp h
    exact ⟨(wt_cyc t).trans hy,by rwa [copies,per_cyc t]⟩
  · rintro ⟨h,g⟩; exact ⟨x,rfl,h,g⟩

def toOrbit (b : Target n k r) : Necklaces n k r :=
  ⟨orbit b.val,b.val,rfl,b.property.2⟩
def orbitsEquiv (n k r : ℕ) [NeZero n] : Target n k r ≃ Necklaces n k r := by
  apply Equiv.ofBijective toOrbit
  constructor
  · intro b b' h
    have e : orbit b.val = orbit b'.val := congrArg Subtype.val h
    have a := origin_eq (orbit_eq.mp e)
    rw [b.property.1,b'.property.1] at a
    exact Subtype.ext a
  · rintro ⟨O,y,rfl,hk,hr⟩
    have e := origin_spec y
    refine ⟨⟨chooseOrigin y,origin_idem _,(wt_cyc e).symm.trans hk,?_⟩,Subtype.ext (orbit_eq.mpr e.symm)⟩
    rwa [copies,← per_cyc e]

def direct (n k r : ℕ) [NeZero n] : Subsets n k r ≃ Necklaces n k r :=
  ((subsetsEquiv n k r).trans (equivOn (recursive n) k r)).trans (orbitsEquiv n k r)

theorem direct_rule (a : Subsets n k r) :
    (direct n k r a).val = orbit ((recursive n).send (Mask a.val)) := rfl
theorem main_bijection (n k r : ℕ) [NeZero n] :
    Function.Bijective (fun a : Subsets n k r =>
      (⟨orbit ((recursive n).send (Mask a.val)), (direct n k r a).property⟩ : Necklaces n k r)) :=
  (direct n k r).bijective

theorem inverse_forward (a : Subsets n k r) :
    (direct n k r).symm (direct n k r a) = a := (direct n k r).symm_apply_apply _
theorem forward_inverse (b : Necklaces n k r) :
    direct n k r ((direct n k r).symm b) = b := (direct n k r).apply_symm_apply _

theorem iff_unique_preimage (x : BW n) (k r : ℕ) :
    (wt x = k ∧ r ≡ k.choose 2 [MOD n / Function.minimalPeriod (turn 1) x]) ↔
    ∃! a : Subsets n k r, ∃ t : ZMod n, turn t ((recursive n).send (Mask a.val)) = x := by
  constructor
  · intro h
    let b : Necklaces n k r := ⟨orbit x,x,rfl,h⟩
    refine ⟨(direct n k r).symm b, ?_, ?_⟩
    · exact orbit_eq.mp (congrArg Subtype.val (forward_inverse b))
    · intro a ha
      apply (direct n k r).injective
      rw [forward_inverse]
      exact Subtype.ext (orbit_eq.mpr ha)
  · rintro ⟨a,ha,_⟩
    have e : (direct n k r a).val = orbit x := orbit_eq.mpr ha
    apply (necklace_condition x k r).mp
    rw [← e]
    exact (direct n k r a).property
end

section
variable {m : ℕ} [NeZero m]
def ungrid (X : Table p m) : BW (p*m) := fun j =>
  let t := (grid (mul_comm p m)).symm j
  X t.2 t.1
theorem rows_ungrid (X : Table p m) : initRows (ungrid X) = X := by
  funext j i
  have a := (grid (mul_comm p m)).symm_apply_apply (i,j)
  change (grid (mul_comm p m)).symm (pos (mul_comm p m) i j) = (i,j) at a
  simp only [initRows,ungrid,a]

def adjustCol (t : ZMod p) (X : Table p m) : Table p m :=
  fun i j => if j = key X then X (t+i) j else X i j
def paste (X : Table p m) (a b : ZMod p) := ungrid (adjustCol b (turn a X))

theorem undo_prep (X : Table p m) : ∃ t, adjustCol t (prep X) = X := by
  have e : key (prep X) = key X := congrArg (fun h => pick h p)
    (show heights (prep X) = heights X from funext fun i => (wt_cyc (col_prep X i)).symm)
  obtain ⟨t,ht⟩ := (col_prep X (key X)).symm
  refine ⟨t,?_⟩
  funext i j
  by_cases a : j = key X
  · rw [adjustCol,e,if_pos a,a];exact congrFun ht i
  · rw [adjustCol,e,if_neg a,prep,if_neg a]

theorem paste_exists {w : BW (p*m)} {X : Table p m} (b : Bundle w X) :
    ∃ a t, paste X a t = w := by
  obtain ⟨a,ha⟩ := b.setup.symm
  obtain ⟨t,ht⟩ := undo_prep (initRows w)
  refine ⟨a,t,init_inj ?_⟩
  rw [paste,rows_ungrid,ha,ht]

def allowedPaste (X : Table p m) (r : ZMod (p*m)) (a : ZMod p × ZMod p) :=
  res (paste X a.1 a.2) = r ∧ Bundle (paste X a.1 a.2) X

open Classical in
def glue (r : ZMod (p*m)) (X : Table p m) : BW (p*m) :=
  if h : ∃ a, allowedPaste X r a then paste X h.choose.1 h.choose.2 else paste X 0 0
theorem glue_self {w : BW (p*m)} {X : Table p m} (b : Bundle w X) :
    glue (res w) X = w := by
  obtain ⟨i,j,e⟩ := paste_exists b
  have h : ∃ a, allowedPaste X (res w) a := by
    refine ⟨(i,j),?_⟩
    change res (paste X i j) = res w ∧ Bundle (paste X i j) X
    rw [e]; exact ⟨rfl,b⟩
  rw [glue,dif_pos h]
  exact h.choose_spec.2.read b h.choose_spec.1 (cyc_refl _)

def childDecode (c : Codec m) (C : Table p m) (v : W p m) : Table p m :=
  fun i => decodeRow c (C i) (v i)

theorem row_inverse {c : Codec m} {w : BW (p*m)} {C X : Table p m}
    (b : Frame c w C X) : childDecode c C (charges X) = X := by
  funext i
  rw [childDecode,b.face,charges,decode_send]

def rebuild (c : Codec m) (r : ZMod (p*m)) (C : Table p m) (v : W p m) : BW (p*m) :=
  glue r (childDecode c C v)
def LocalData (c : Codec m) (r : ZMod (p*m)) (y : BW (p*m)) (C : Table p m) (v : W p m) :=
  let X := childDecode c C v
  let w := rebuild c r C v
  res w = r ∧ Frame c w C X ∧ charges X = v ∧ Cyc (weave (route w C X)) y

theorem peel_step (c : Codec m) (r : ZMod (p*m)) (y : BW (p*m))
    (h : (period y : ZMod (p*m))*(r - (T (wt y) : ZMod (p*m)))=0) :
    ∃ C v, LocalData c r y C v := by
  let w := decodeRow (stepCodec p c) y (r - (T (wt y) : ZMod (p*m)))
  have a := send_decode (stepCodec p c) y _ h
  have e : Cyc (layer c w) y := origin_read a.1
  have b := frame_top c w
  have ww : wt w = wt y := by
    rw [← frame_count b (route_pattern _ _ _)]
    exact wt_cyc e
  have rr : res w = r := by
    have rr' : charge w = r - (T (wt y) : ZMod (p*m)) := a.2
    rwa [charge,ww,sub_left_inj] at rr'
  refine ⟨top c w,charges (children c w),?_⟩
  unfold LocalData
  dsimp only
  rw [rebuild,row_inverse b,← rr,glue_self b.1]
  exact ⟨rfl,b,rfl,e⟩

theorem inverse_step {c : Codec m} {r : ZMod (p*m)} {y : BW (p*m)}
    {C : Table p m} {v : W p m} (b : LocalData c r y C v) :
    decodeRow (stepCodec p c) y (r - (T (wt y) : ZMod (p*m))) = rebuild c r C v := by
  let w := rebuild c r C v
  let X := childDecode c C v
  have hw : Frame c w C X := b.2.1
  have eq : Cyc (weave (route w C X)) y := b.2.2.2
  have wt' := (frame_count hw (route_pattern _ _ _)).symm.trans (wt_cyc eq)
  have q : r - (T (wt y) : ZMod (p*m)) = charge w := by
    rw [charge,wt',show res w=r from b.1]
  rw [q]
  have z : (period y : ZMod (p*m)) * charge w = 0 := by
    rw [← per_cyc eq]
    exact route_ann hw
  have a := send_decode (stepCodec p c) y _ z
  exact route_read (frame_top c _) hw a.2 ((origin_read a.1).trans eq.symm)

theorem local_unique {c : Codec m} {r : ZMod (p*m)} {y : BW (p*m)}
    {C C' : Table p m} {v v' : W p m} (b : LocalData c r y C v) (b' : LocalData c r y C' v') :
    C = C' ∧ Cyc v v' := by
  have a := b.2.1
  have a' := b'.2.1
  have e := b.2.2.2.trans b'.2.2.2.symm
  have u := a.1.setup
  rw [← inverse_step b,inverse_step b'] at u
  obtain ⟨s,hs⟩ := u.symm.trans a'.1.setup
  refine ⟨frame_same a a' (route_pattern _ _ _) (route_pattern _ _ _) e,s,?_⟩
  have v1 := b.2.2.1
  rw [← b'.2.2.1,← hs]
  exact congrArg (turn s) v1.symm
end

section
theorem recursive_step (n : ℕ) [NeZero n] (h : n ≠ 1) :
    let _ : Fact n.minFac.Prime := ⟨Nat.minFac_prime h⟩
    let _ : NeZero (n/n.minFac) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n)
      (Nat.minFac_dvd n)) (Nat.minFac_prime h).pos).ne'⟩
    recursive n = transfer (Nat.mul_div_cancel' (Nat.minFac_dvd n))
      (stepCodec n.minFac (recursive (n/n.minFac))) := by
  rw [recursive,Nat.strongRecOn_eq]
  dsimp only
  rw [dif_neg h]
  rfl

theorem recursive_base : recursive 1 = unitCodec := by
  rw [recursive,Nat.strongRecOn_eq]
  rfl

/-- Abstract cost of the same recursion tree, with a weight assigned to each node. -/
def budget (localCost : ℕ → ℕ) (n : ℕ) : ℕ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact if h : 1 < n then
      localCost n + n.minFac * ih (n/n.minFac)
        (Nat.div_lt_self (by omega) (Nat.minFac_prime h.ne').one_lt)
      else localCost n

theorem budget_step (f : ℕ → ℕ) {n : ℕ} (h : 1 < n) :
    budget f n = f n + n.minFac * budget f (n/n.minFac) := by
  rw [budget,Nat.strongRecOn_eq,dif_pos h]
  rfl
theorem budget_bound (f B : ℕ → ℕ) (mono : Monotone B)
    (bound : ∀ n, 0<n → f n ≤ n^2*B n) (n : ℕ) (hn : 0<n) :
    budget f n ≤ 2*n^2*B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 1 < n
    · let m := n / n.minFac
      let p := n.minFac
      have hp : 2 ≤ p := (Nat.minFac_prime h.ne').two_le
      have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.minFac_dvd n)) (by omega)
      have eq : p*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have lt : m < n := Nat.div_lt_self hn hp
      rw [budget_step f h]
      have a : p*budget f m ≤ n^2*B n := calc
        _ ≤ p*(2*m^2*B m) := Nat.mul_le_mul_left _ (ih _ lt hm)
        _ ≤ p*(p*m^2*B n) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) (mono lt.le))
        _ = (p*m)^2 * B n := by ring
        _ = _ := by rw [eq]
      exact (Nat.add_le_add (bound _ hn) a).trans (by apply le_of_eq; ring)
    · rw [budget,Nat.strongRecOn_eq,dif_neg h]
      exact (bound _ hn).trans (by rw [mul_assoc]; omega)
end

end Rows
end

