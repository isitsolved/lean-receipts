import CapSigned101

/-!
# Finite thin-strip bound for first-order position errors

With H root count, L position future, t=H/4^k and 6 H L ≤ 3^k t²,
one has 3^k Σ[(h_U-t)²+6t L_U] ≤ 6 H L at level k and h_U≤2t
on that level. A test supported on only N of the level-k cells,
bounded and Lipschitz at that scale by B, therefore has squared
unnormalized discrepancy ≤ 36 B² N H L / 3^k. The test may have
jumps across the level-k cell boundaries.
-/
namespace CapStrip101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m₀ : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {h L G : Tag → R} {t : R} {a root : Tag} {k : Nat}

def debt (h L : Tag → R) (t : R) (a : Tag) := (h a-t)*(h a-t)+6*t*L a

theorem debt_pos (hl : ∀ a, 0 ≤ L a) (ht : 0 ≤ t) (a : Tag) :
    0 ≤ debt h L t a := by
  have := sq_nonneg (h a-t)
  have := OrderedRing.mul_nonneg ht (hl a)
  unfold debt
  grind

theorem swing_all (hc : Conserved h) (a : Tag) :
    16*h a*swing h a =
      16*mass (children a) (fun b => h b*h b)-4*h a*h a := by
  by_cases hx : 0 < h a
  · exact swing_id hc hx
  have hh : h a=0 := by have := hc.1 a; grind
  have hz (b : Tag) (hb : b ∈ children a) : h b*h b=0 := by
    have he : h b=0 := by have := hc.down hb; have := hc.1 b; grind
    rw [he]
    grind
  rw [mass_congr _ hz,mass_zero,hh]
  grind

theorem debt_step (hc : Conserved h) (hr : Recurs L (swing h))
    (ha : h a ≤ 2*t) :
    3*mass (children a) (debt h L (t/4)) ≤ debt h L t a := by
  have he (b : Tag) : debt h L (t/4) b = h b*h b -
      (2*(t/4))*h b+(t/4)*(t/4)+6*(t/4)*L b := by unfold debt; grind
  rw [mass_congr _ (fun b _ => he b),mass_add,mass_add,mass_sub,mass_mul,hc.2,mass_four,mass_mul]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right ha (swing_bounds hc a).1
  have h₂ := congrArg (fun x => t*x) (hr a)
  unfold follow at h₂
  have h₃ := swing_all hc a
  have h₄ := sq_nonneg (h a-t)
  have h₅ := Field.div_mul_cancel (x := t) (by grind : (4:R) ≠ 0)
  unfold debt
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem rows_next (k : Nat) (a : Tag) :
    rows (k+1) a=(rows k a).flatMap children := by
  induction k generalizing a with
  | zero =>
    simp only [rows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    simp
  | succ k ih =>
    change (children a).flatMap (rows (k+1)) = ((children a).flatMap (rows k)).flatMap children
    rw [List.flatMap_assoc]
    exact congrArg (fun f => (children a).flatMap f) (funext ih)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem three_succ (k : Nat) : cnt R (3^(k+1))=3*cnt R (3^k) := by
  rw [Nat.pow_succ,cnt_mul]
  have : cnt R 3=3 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_zero]; grind
  rw [this]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem four_succ (k : Nat) : cnt R (4^(k+1))=4*cnt R (4^k) := by
  rw [Nat.pow_succ,cnt_mul]
  have : cnt R 4=4 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero]; grind
  rw [this]
  grind

theorem twice (ht : 0 ≤ t) (hl : ∀ a, 0 ≤ L a)
    (hb : cnt R (3^k)*mass (rows k root) (debt h L t) ≤ cnt R (3^k)*t*t)
    (ha : a ∈ rows k root) : h a ≤ 2*t := by
  have hm := one_term (f := debt h L t) (fun b _ => debt_pos hl ht b) ha
  have he := OrderedRing.mul_nonneg ht (hl a)
  have hp := cnt_pos (R := R) (show 0 < 3^k from Nat.pow_pos (by decide))
  have hx : mass (rows k root) (debt h L t) ≤ t*t := le_mul_cancel hp (by grind)
  unfold debt at hm hx
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (by grind : 0 < h a-2*t) (by grind : 0 < h a)
  grind

theorem envelope (hc : Conserved h) (hl : ∀ a, 0 ≤ L a) (hr : Recurs L (swing h))
    (ht : 0 ≤ t) (hu : cnt R (4^k)*t=h root)
    (hsmall : 6*h root*L root ≤ cnt R (3^k)*t*t) :
    cnt R (3^k)*mass (rows k root) (debt h L t) ≤ 6*h root*L root := by
  induction k generalizing t with
  | zero =>
    have h₀ : cnt R 1=1 := by rw [cnt_succ,cnt_zero]; grind
    rw [Nat.pow_zero,h₀] at hu
    rw [Nat.pow_zero,h₀,rows,mass_cons,mass_nil]
    have he : t=h root := by grind
    rw [he,debt]
    grind
  | succ k ih =>
    rw [four_succ] at hu
    rw [three_succ] at hsmall
    have hp := OrderedRing.mul_nonneg (cnt_nonneg (R := R) (3^k)) (sq_nonneg t)
    have h₁ := ih (t := 4*t) (by grind) (by grind) (by grind)
    have h₂ (a : Tag) (ha : a ∈ rows k root) :
        3*mass (children a) (debt h L t) ≤ debt h L (4*t) a := by
      have hx : h a ≤ 2*(4*t) := twice (by grind) hl (by grind) ha
      have he : 4*t/4=t := by
        have := Field.div_mul_cancel (x := 4*t) (by grind : (4:R) ≠ 0)
        grind
      have hh := debt_step hc hr hx
      rw [he] at hh
      exact hh
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (mass_le _ h₂)
      (cnt_nonneg (R := R) (3^k))
    rw [mass_mul] at h₃
    rw [rows_next,flat_mass,three_succ]
    grind

variable {f : V×V → R} {avg : Tag → R} {B : R}

noncomputable def cell (p : Prepared v) (f : V×V → R) (avg : Tag → R) (t : R) (a : Tag) :=
  mass (tileAtoms p a) f-t*avg a

def CellTest (p : Prepared v) (f : V×V → R) (avg : Tag → R) (B : R) (a : Tag) :=
  Box B (avg a) ∧ ∃ b : R, Regular p a b f avg ∧ size p b a*size p b a ≤ B*B

theorem cell_bound (ha : Accumulates R)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (ht : 0 ≤ t) (hh : counts p a ≤ 2*t) (hf : CellTest p f avg B a) :
    cell p f avg t a*cell p f avg t a ≤ 6*B*B*debt (counts p) L t a := by
  obtain ⟨ha',b,hb,hb'⟩ := hf
  have hl := (hs.posBound a).1
  have hpos := position_bound ha hs hb
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right
    (mul_le (sq_nonneg (size p b a)) (hs.conserved.1 a) hb' hh) hl
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (box_sq ha') (sq_nonneg (counts p a-t))
  have h₃ := sq_nonneg (loc p f avg a-(counts p a-t)*avg a)
  have h₄ := OrderedRing.mul_nonneg (sq_nonneg B) (sq_nonneg (counts p a-t))
  have h₅ := OrderedRing.mul_nonneg (sq_nonneg B) (OrderedRing.mul_nonneg ht hl)
  have he : cell p f avg t a=loc p f avg a+(counts p a-t)*avg a := by unfold cell loc; grind
  rw [he]
  unfold debt
  grind

theorem level_mass (p : Prepared v) (f : V×V → R) (k : Nat) (root : Tag) :
    mass (rows k root) (fun a => mass (tileAtoms p a) f)=mass (tileAtoms p root) f := by
  induction k generalizing root with
  | zero => rw [rows,mass_cons,mass_nil]; grind
  | succ k ih =>
    rw [rows,flat_mass,mass_congr _ (fun a _ => ih a),← flat_mass]
    exact perm_mass (partition p.gauge.pos root v.all v.pt) _

theorem thin (ha : Accumulates R)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (ht : 0 ≤ t) (hu : cnt R (4^k)*t=counts p root)
    (hsmall : 6*counts p root*L root ≤ cnt R (3^k)*t*t)
    (active : Tag → Prop)
    (hf : ∀ a ∈ rows k root, active a → CellTest p f avg B a)
    (hz : ∀ a ∈ rows k root, ¬active a → cell p f avg t a=0) :
    let e := mass (tileAtoms p root) f-t*mass (rows k root) avg
    cnt R (3^k)*(e*e) ≤ 36*B*B*cnt R (choose (rows k root) active).length*counts p root*L root := by
  have hl (b : Tag) := (hs.posBound b).1
  have hw := envelope hs.conserved hl hs.posRec ht hu hsmall
  let x := fun a => mask (active a) (1:R)
  let z := fun a => 6*B*B*debt (counts p) L t a
  let err := cell p f avg t
  have hx (a : Tag) (_ : a ∈ rows k root) : 0 ≤ x a := by
    unfold x mask
    split <;> grind
  have hp (a : Tag) (_ : a ∈ rows k root) : 0 ≤ z a :=
    OrderedRing.mul_nonneg (by have := sq_nonneg B; grind) (debt_pos hl ht a)
  have he (a : Tag) (h : a ∈ rows k root) : err a*err a ≤ x a*z a := by
    unfold x err
    by_cases hh : active a
    · have h₂ : counts p a ≤ 2*t := twice ht hl (by grind) h
      have hb := cell_bound ha hs ht h₂ (hf a h hh)
      rw [mask_true hh]
      unfold z
      grind
    · rw [hz a h hh,mask_false hh]
      grind
  have h₁ := weighted _ hx hp he
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (cnt_nonneg (R := R) (3^k))
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hw
    (OrderedRing.mul_nonneg (sq_nonneg B) (mass_nonneg _ hx))
  unfold z err cell at h₂
  rw [mass_sub,mass_mul,level_mass,mass_mul] at h₂
  rw [← tally_cnt]
  change cnt R (3^k)*((mass (tileAtoms p root) f-t*mass (rows k root) avg)*
    (mass (tileAtoms p root) f-t*mass (rows k root) avg)) ≤
    36*B*B*mass (rows k root) x*counts p root*L root
  grind

end CapStrip101

#print axioms CapStrip101.debt_step
#print axioms CapStrip101.envelope
#print axioms CapStrip101.twice
#print axioms CapStrip101.level_mass
#print axioms CapStrip101.cell_bound
#print axioms CapStrip101.thin
