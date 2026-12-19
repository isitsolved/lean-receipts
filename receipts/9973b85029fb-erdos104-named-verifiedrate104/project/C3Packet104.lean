import C3Expr104

/-! The tagged eliminant polynomial. -/
namespace Erdos104C3
noncomputable section
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S]

namespace Expr

def move (b : Bool) : Expr R → Expr R[X]
  | .atom r => .atom (C r)
  | .fst => if b then .sub (.atom 0) .fst else .fst
  | .snd => if b then .sub (.atom 0) .snd else .snd
  | .trd => if b then .sub (.atom 0) .trd else .trd
  | .add x y => .add (move b x) (move b y)
  | .sub x y => .sub (move b x) (move b y)
  | .mul x y => .mul (move b x) (move b y)

def tag (m : ℕ) (e : Expr R) : Expr R[X] :=
  .add (.atom X) (.add (move false e) (.mul (.atom m) (move true e)))

def test (a b c : R) (e : Expr R) (m : ℕ) :=
  norm (C a) (C b) (C c) (tag m e)

variable {φ : R →+* S} {g : Gauge R} {v : Gauge S} {e : Expr R}
    {u t T B h : ℝ} {x y z : S} {a b c : R}

omit [Nontrivial R] [Nontrivial S] in
theorem mapRingHom_apply (φ : R →+* S) (p : R[X]) : mapRingHom φ p = p.map φ := rfl

omit [Nontrivial R] [Nontrivial S] in
theorem run_move (φ : R →+* S) (x y z : S) (e : Expr R) (b : Bool) :
    run (mapRingHom φ) (C x) (C y) (C z) (move b e) =
    C (run φ (if b then -x else x) (if b then -y else y) (if b then -z else z) e) := by
  induction e <;> simp_all [run,move,mapRingHom_apply] <;> split_ifs <;> simp [run]

omit [Nontrivial R] [Nontrivial S] in
theorem run_tag (φ : R →+* S) (x y z : S) (e : Expr R) (m : ℕ) :
    ∏ i, runSigns (mapRingHom φ) (C x) (C y) (C z) (tag m e) i =
      Gauge.packet (Gauge.mix (runSigns φ x y z e) m) := by
  have w (q : S) (b : Bool) : sg (C q) b = C (sg q b) := by cases b <;> simp [sg]
  have l (q : S) (b : Bool) : -sg q b = sg q (!b) := by cases b <;> simp [sg]
  refine prod_congr rfl fun i _ => ?_
  simp only [runSigns,tag,w,run,run_move,Gauge.mix,flip,l,map_natCast,
    map_add,map_mul,mapRingHom_apply,map_X,Bool.false_eq_true,↓reduceIte]

omit [Nontrivial R] [Nontrivial S] in
theorem Bound.lift (p : Bound v φ u t e) (b : Bool) (s : ℝ) :
    Bound (v.poly s) (mapRingHom φ) u t (move b e) := by
  induction p with
  | atom r =>
    apply Bound.atom
    rw [mapRingHom_apply,map_C]
    exact r.const _
  | fst => cases b;exact .fst;exact .sub (bound_zero ..) .fst
  | snd => cases b;exact .snd;exact .sub (bound_zero ..) .snd
  | trd => cases b;exact .trd;exact .sub (bound_zero ..) .trd
  | add _ _ p q => exact p.add q
  | sub _ _ p q => exact p.sub q
  | mul _ _ p q => exact p.mul q
  | down _ l p => exact p.down l

omit [Nontrivial R] in
theorem Bound.tag (p : Bound v φ u (-B) e) (m : ℕ) (pos : 0 ≤ T) :
    Bound (v.poly (T-B)) (mapRingHom φ) u (-B) (Expr.tag m e) := by
  have d : (v.poly (T-B)).high 0 ((mapRingHom φ) (m:R[X])) := by
    rw [map_natCast]
    induction m with
    | zero => rw [Nat.cast_zero];exact Gauge.zero ..
    | succ m ih => rw [Nat.cast_succ];exact ih.add (Gauge.one _)
  have l := p.lift false (T-B)
  have r := p.lift true (T-B)
  have w : (v.poly (T-B)).high (-B) (mapRingHom φ X) := by
    rw [mapRingHom_apply,map_X]
    exact (v.variableHigh _).down (by linarith)
  exact (Bound.atom w).add (l.add (((Bound.atom d).mul r).down (by linarith)))

omit [Nontrivial R] [Nontrivial S] in
theorem Root.lift (p : Root v φ u h x a) (s : ℝ) :
    Root (v.poly s) (mapRingHom φ) u h (C x) (C a) := by
  refine ⟨p.bound.const _,?_⟩
  rw [mapRingHom_apply,map_C,←map_mul]
  exact ⟨p.approx.left.const _,p.approx.right.const _,by rw [←map_sub];exact p.approx.close.const _⟩

omit [Nontrivial R] [Nontrivial S] in
theorem mapNorm (r : R[X]) (T : ℝ) (iso : ∀ p, v.v (φ p) = g.v p) :
    (v.poly T).v (mapRingHom φ r) = (g.poly T).v r := by
  rw [mapRingHom_apply,Gauge.v_poly,Gauge.v_poly,gaussNorm,gaussNorm]
  have inj : Function.Injective φ := by
    intro a b e
    have h := iso (a-b)
    rw [map_sub,e,sub_self,map_zero,eq_comm] at h
    exact sub_eq_zero.mp ((g.v.eq_zero).mp h)
  simp only [support_map_of_injective _ inj,coeff_map,iso]

omit [Nontrivial R] in
theorem pkt_floor (v : Gauge S) (x : Sign → S) (A : ℝ) :
    Real.exp (-(8*A)) ≤ (v.poly A).v (Gauge.packet x) := by
  unfold Gauge.packet
  rw [map_prod]
  have h := prod_le_prod (s:=(univ : Finset Sign))
    (fun _ _ => (Real.exp_pos (-A)).le)
    (fun i _ => (le_max_left ..).trans_eq (v.linear A (x i)).symm)
  rw [prod_const,card_univ,show Fintype.card Sign=8 by decide,←Real.exp_nat_mul] at h
  simpa using h

omit [Nontrivial R] in
theorem Bound.array (l : Bound v φ u (-B) e)
    (r : Root v φ u h x a) (s : Root v φ u h y b) (q : Root v φ u h z c)
    (iso : ∀ p, v.v (φ p) = g.v p) (ht : 0 ≤ T) (hp : 8*T < h) (m : ℕ) :
    (g.poly (T-B)).v (test a b c e m) =
    (v.poly (T-B)).v (Gauge.packet (Gauge.mix (runSigns φ x y z e) m)) := by
  have n := (l.tag m ht).total (r.lift _) (s.lift _) (q.lift _)
  rw [run_tag] at n
  rw [←mapNorm _ _ iso]
  exact n.symm.value ((Real.exp_lt_exp.mpr (by linarith : -(h+8*(-B)) < -(8*(T-B)))).trans_le
    (pkt_floor _ _ _))

theorem Bound.base (l : Bound g (RingHom.id R) u (-B) e)
    (r : g.high (u+u) a) (s : g.high (u+u) b) (q : g.high (u+u) c) :
    (g.poly (-B)).high (-(8*B)) (test a b c e 0) := by
  have k := l.tag 0 (le_refl (0:ℝ))
  have aux {x : R} (hx : g.high (u+u) x) :
      (g.poly (0-B)).high (u+u) (mapRingHom (RingHom.id R) (C x)) := by
    rw [mapRingHom_apply,map_C,RingHom.id_apply]
    exact hx.const _
  have p := (((k.cut (aux r)).cut (aux s)).cut (aux q))
  have h := p.eval ((g.poly (0-B)).zero u) ((g.poly (0-B)).zero u) ((g.poly (0-B)).zero u)
  rw [←run_norm,zero_sub] at h
  rw [Gauge.high,←mapNorm _ _ (φ:=RingHom.id R) (v:=g) (fun _ => rfl)]
  have eq : mapRingHom (RingHom.id R) = RingHom.id R[X] := by
    ext p <;> simp
  rw [eq] at h ⊢
  exact h.down (by linarith)


omit [Nontrivial R] in
theorem Bound.isometry (l : Bound v φ u (-B) e)
    (r : Root v φ u h x a) (s : Root v φ u h y b) (q : Root v φ u h z c)
    (iso : ∀ p, v.v (φ p) = g.v p) (ht : 0 ≤ T) (hp : 8*T < h)
    (eq : ∀ i, v.v (runSigns φ x y z e (flip i)) = v.v (runSigns φ x y z e i))
    (m : ℕ) :
    (g.poly (T-B)).v (test a b c e m) ≤ (g.poly (T-B)).v (test a b c e 0) := by
  rw [l.array r s q iso ht hp,l.array r s q iso ht hp]
  unfold Gauge.packet
  rw [map_prod,map_prod]
  apply prod_le_prod (fun _ _ => (v.poly _).v.nonneg _)
  intro i _
  rw [v.linear,v.linear]
  apply max_le_max le_rfl
  simp only [Gauge.mix,Nat.cast_zero,zero_mul,add_zero]
  apply (v.ultra _ _).trans
  apply max_le le_rfl
  rw [map_mul,eq]
  have unit : v.v (m:S) ≤ 1 := by
    induction m with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ]
      exact (v.ultra _ _).trans (max_le ih (map_one v.v).le)
  exact mul_le_of_le_one_left (v.v.nonneg _) unit

end Expr
end
end Erdos104C3
