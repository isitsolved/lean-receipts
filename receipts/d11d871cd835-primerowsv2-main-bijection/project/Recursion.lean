import Equal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Rows
open Finset Wheel
variable {p : ℕ} [Fact p.Prime]

section
variable {m : ℕ} [NeZero m]
open Classical in
def route (w : BW (p*m)) (C X : Table p m) :=
  if Flat C then sameRows w C X else distinctRows C X

theorem route_pattern (w : BW (p*m)) (C X : Table p m) : Pattern C (route w C X) := by
  unfold route
  split
  · next h => exact make_pattern h _
  · exact distinct_pattern _ _

variable {c : Codec m} {w w' : BW (p*m)} {C C' X X' : Table p m}
theorem route_ann (b : Frame c w C X) :
    (period (weave (route w C X)) : ZMod (p*m))*charge w=0 := by
  rw [annihilator,route]
  split
  · exact same_ann b (by assumption)
  · exact distinct_ann b (by assumption)

theorem route_read (a : Frame c w C X) (b : Frame c w' C' X')
    (r : charge w = charge w')
    (e : Cyc (weave (route w C X)) (weave (route w' C' X'))) : w=w' := by
  have eq := frame_same a b (route_pattern _ _ _) (route_pattern _ _ _) e
  subst C'
  rw [charge,charge,a.wt_row,b.wt_row,sub_left_inj] at r
  by_cases h : Flat C
  · rw [route,route,if_pos h,if_pos h] at e
    exact same_read a b h r e
  · rw [route,route,if_neg h,if_neg h] at e
    exact distinct_read a b h r e

def top (c : Codec m) (w : BW (p*m)) := (frame_exists c w).choose
def children (c : Codec m) (w : BW (p*m)) := (frame_exists c w).choose_spec.choose
theorem frame_top (c : Codec m) (w : BW (p*m)) :
    Frame c w (top c w) (children c w) := (frame_exists c w).choose_spec.choose_spec
def layer (c : Codec m) (w : BW (p*m)) :=
  weave (route w (top c w) (children c w))

theorem origin_idem {n : ℕ} {α : Type} (x : Vec n α) :
    chooseOrigin (chooseOrigin x) = chooseOrigin x := (origin_eq (origin_spec x)).symm
theorem origin_read {n : ℕ} {α : Type} {x y : Vec n α} (e : chooseOrigin x = chooseOrigin y) :
    Cyc x y := by
  have a := origin_spec x
  rw [e] at a
  exact a.trans (origin_spec y).symm

def stepCodec (p : ℕ) [Fact p.Prime] (c : Codec m) : Codec (p*m) where
  send w := chooseOrigin (layer c w)
  norm _ := origin_idem _
  count w := (wt_cyc (origin_spec _)).symm.trans (frame_count (frame_top c w) (route_pattern _ _ _))
  eligible w := by
    rw [← per_cyc (origin_spec _)]
    exact route_ann (frame_top c w)
  recover := by
    intro w w' r e
    exact route_read (frame_top c w) (frame_top c w') r (origin_read e)
end

def unitCodec : Codec 1 where
  send w := w
  norm w := ((origin_spec w).eq_of_flat (fun i => congrArg w (Subsingleton.elim i 0))).symm
  count _ := rfl
  eligible _ := Subsingleton.elim _ _
  recover _ e := e

def transfer {a n : ℕ} [NeZero a] [NeZero n] (e : a=n) (c : Codec a) : Codec n := by
  subst n; exact c

def recursive (n : ℕ) : ∀ [NeZero n], Codec n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nn
    by_cases h : n = 1
    · subst n; exact unitCodec
    · have hp := Nat.minFac_prime h
      let p := n.minFac
      let m := n / p
      let _ : Fact p.Prime := ⟨hp⟩
      have eq : p*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : 0 < m := Nat.pos_of_mul_pos_left (eq.symm ▸ (NeZero.pos n) : 0 < p*m)
      let _ : NeZero m := ⟨hm.ne'⟩
      have lt : m < n := Nat.div_lt_self (NeZero.pos n) hp.one_lt
      have out := stepCodec p (ih m lt)
      exact transfer eq out

section
variable {n : ℕ} [NeZero n]
def mark (x : BW n) (q : ZMod n) := turn ((digit x q).val : ZMod n) x
theorem mark_cyc (x : BW n) (q : ZMod n) : Cyc x (mark x q) := ⟨_,rfl⟩
theorem mark_injective {x : BW n} {q r : ZMod n} (a : (period x : ZMod n)*q=0)
    (b : (period x : ZMod n)*r=0) (e : mark x q = mark x r) : q=r := by
  rw [mark,mark,per_eq,map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at e
  exact (digit_spec x q a).symm.trans ((congrArg (character x) e).trans (digit_spec x r b))

def tagged (c : Codec n) (w : BW n) := mark (c.send w) (charge w)
theorem tagged_injective (c : Codec n) : Function.Injective (tagged c) := by
  intro u v e
  have a : Cyc (c.send u) (tagged c u) := mark_cyc _ _
  rw [e] at a
  have eq := origin_eq (a.trans (mark_cyc (c.send v) (charge v)).symm)
  rw [c.norm,c.norm] at eq
  apply c.recover _ eq
  have h := c.eligible u
  unfold tagged at e
  rw [eq] at e h
  exact mark_injective h (c.eligible v) e

def rotateEquiv (c : Codec n) : Equiv.Perm (BW n) :=
  Equiv.ofBijective (tagged c) ⟨tagged_injective c,Finite.surjective_of_injective (tagged_injective c)⟩
def decodeRow (c : Codec n) (x : BW n) (q : ZMod n) :=
  (rotateEquiv c).symm (mark (chooseOrigin x) q)
theorem decode_send (c : Codec n) (w : BW n) :
    decodeRow c (c.send w) (charge w) = w := by
  rw [decodeRow,c.norm]
  exact (rotateEquiv c).symm_apply_apply w
theorem send_decode (c : Codec n) (x : BW n) (q : ZMod n) (h : (period x : ZMod n)*q=0) :
    c.send (decodeRow c x q) = chooseOrigin x ∧ charge (decodeRow c x q) = q := by
  let w := decodeRow c x q
  have he : mark (c.send w) (charge w) = mark (chooseOrigin x) q :=
    (rotateEquiv c).apply_symm_apply _
  have ce := mark_cyc (c.send w) (charge w)
  rw [he] at ce
  have eq := origin_eq (ce.trans (mark_cyc (chooseOrigin x) q).symm)
  rw [c.norm,origin_idem] at eq
  have e := c.eligible w
  rw [eq] at he e
  exact ⟨eq, mark_injective e (by rwa [← per_cyc (origin_spec x)]) he⟩

theorem decode_cyclic (c : Codec n) {x y : BW n} (q : ZMod n) (h : Cyc x y) :
    decodeRow c x q = decodeRow c y q := by rw [decodeRow,decodeRow,origin_eq h]

def Source (n k r : ℕ) [NeZero n] :=
  {w : BW n // wt w = k ∧ res w = (r : ZMod n)}
def Target (n k r : ℕ) [NeZero n] :=
  {x : BW n // chooseOrigin x = x ∧ wt x = k ∧ r ≡ T k [MOD copies x]}

theorem correct_mod (x : BW n) (k r : ℕ) :
    (period x : ZMod n)*((r : ZMod n)-T k)=0 ↔ r ≡ T k [MOD copies x] := by
  rw [mul_sub,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  have e : ∀ a b, a ≡ b [MOD n] ↔ a ≡ b [MOD period x * copies x] := by
    intro a b; rw [mul_comm (period x),← cfMul]
  rw [e]
  exact ⟨Nat.ModEq.mul_left_cancel' (per_pos x).ne',Nat.ModEq.mul_left' _⟩

def forwardOn (c : Codec n) {k r : ℕ} (a : Source n k r) : Target n k r :=
  ⟨c.send a.val,c.norm _, (c.count a.val).trans a.property.1,
    (correct_mod _ _ _).mp (by
      have u := c.eligible a.val
      rwa [charge,a.property.1,a.property.2] at u)⟩

def inverseOn (c : Codec n) {k r : ℕ} (b : Target n k r) : Source n k r := by
  let y := decodeRow c b.val ((r : ZMod n) - T k)
  have e := send_decode c b.val _ ((correct_mod _ _ _).mpr b.property.2.2)
  have s : wt y = k := by
    unfold y
    rw [← c.count,e.1,b.property.1,b.property.2.1]
  refine ⟨y,s,?_⟩
  have r' : charge y = (r : ZMod n) - T k := e.2
  rw [charge,s,sub_left_inj] at r'
  exact r'

def equivOn (c : Codec n) (k r : ℕ) : Source n k r ≃ Target n k r where
  toFun := forwardOn c
  invFun := inverseOn c
  left_inv a := by
    apply Subtype.ext
    change decodeRow c (c.send a.val) ((r : ZMod n) - T k) = a.val
    have e := decode_send c a.val
    rwa [charge,a.property.1,a.property.2] at e
  right_inv b := by
    apply Subtype.ext
    exact (send_decode c b.val _ ((correct_mod _ _ _).mpr b.property.2.2)).1.trans b.property.1
end

end Rows
end

