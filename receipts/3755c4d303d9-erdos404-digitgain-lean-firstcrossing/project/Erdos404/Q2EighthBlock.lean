import Erdos404.Q2EighthTable
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three.Eighth
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 2000000
section
variable {α : Type} {Q : ℕ}

def codes (y : ℕ) := triples (9*y) (modulus y)

lemma pairs_exact (y : ℕ) :
    (modulus y : ℝ) * pairs (codes y) = (fee y : ℝ) * 81 := by
  exact_mod_cast (show modulus y * pairs (codes y) = fee y * 81 from lookup y)

def factor3 (y : ℕ) : ℝ := (fee y : ℝ)/576

theorem blockMoment (y : ℕ) (P : Finset α)
    (f : α → Fin (codes y).length → Fin Q) (scale : ℝ) (hQ : 0 < Q)
    (h : ∀ p ∈ P, ∀ i j, f p i = f p j → (codes y).get i = (codes y).get j) :
    (∑ u, (scale * Q / 216 * ∑ p ∈ P, hits (f p) u)^2) / Q ≤
      (scale * P.card)^2 * (Q / (modulus y : ℝ)) * factor3 y := by
  simp only [mul_pow, ← mul_sum]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mixture P _ f h) (sq_nonneg _)) (by positivity)).trans ?_
  have hp : (0:ℝ) < modulus y := by unfold modulus; positivity
  have e := pairs_exact y
  rw [show (pairs (codes y) : ℝ) = fee y * 81 / (modulus y : ℝ) by
    rw [eq_div_iff hp.ne',mul_comm];exact e]
  unfold factor3
  apply le_of_eq
  field_simp
  ring

lemma one_factor (i : ℕ) : 1 ≤ factor3 i := by
  have h : (576:ℝ) ≤ fee i := by exact_mod_cast price_min i
  unfold factor3
  linarith

def window (y r : ℕ) := ∏ i ∈ range r, factor3 (y+i)

lemma cycle_shift (y : ℕ) : window y 729 = window 0 729 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have e := prod_range_succ' (fun i => factor3 (y+i)) 729
    rw [prod_range_succ] at e
    simp only [Nat.add_zero] at e
    have per : factor3 (y+729) = factor3 y := by simp [factor3, fee]
    rw [per] at e
    have pos := one_factor y
    rw [← ih]
    apply mul_right_cancel₀ (show factor3 y ≠ 0 by linarith)
    unfold window
    convert e.symm using 2
    apply prod_congr rfl
    intro i _
    rw [show y+1+i=y+(i+1) by omega]

theorem cycle_power (y : ℕ) : window y 729 ^ 3 ≤ (3:ℝ)^820 := by
  rw [cycle_shift]
  have h := period_check
  rw [List.prod_ofFn, Fin.prod_univ_eq_prod_range fee] at h
  have he : window 0 729 = (cycleNumerator : ℝ)/576^729 := by
    simp only [window,Nat.zero_add,factor3,prod_div_distrib,prod_const,card_range,← Nat.cast_prod,h]
  rw [he, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast cycle_bound.le

lemma window_add (y a b : ℕ) : window y (a+b) = window y a * window (y+a) b := by
  simp only [window, prod_range_add,Nat.add_assoc]

lemma window_one (y r : ℕ) : 1 ≤ window y r :=
  one_le_prod (fun _ _ => one_factor _)

theorem window_power (y r : ℕ) :
    window y r ^ 3 ≤ (3:ℝ)^(820*(r/729+1)) := by
  have full (j : ℕ) : window y (729*j) ^ 3 ≤ (3:ℝ)^(820*j) := by
    induction j with
    | zero => simp [window]
    | succ j ih =>
      rw [Nat.mul_succ, window_add, mul_pow, Nat.mul_succ 820, pow_add]
      exact mul_le_mul ih (cycle_power _) (pow_nonneg (zero_le_one.trans (window_one _ _)) _) (by positivity)
  let t := 729*(r/729+1)
  have ht : r ≤ t := by unfold t;omega
  refine le_trans ?_ (full (r/729+1))
  apply pow_le_pow_left₀ (show 0 ≤ window y r from zero_le_one.trans (window_one _ _))
  change window y r ≤ window y t
  conv_rhs => rw [← Nat.add_sub_of_le ht, window_add]
  exact le_mul_of_one_le_right (zero_le_one.trans (window_one _ _)) (window_one _ _)

lemma code_lt (y : ℕ) (i : Fin (codes y).length) : (codes y).get i < modulus y := by
  have hi := List.get_mem (codes y) i
  unfold codes triples at hi
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hi
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,_,hc⟩ := List.mem_map.mp hb
  unfold codes triples
  rw [← hc]
  exact Nat.mod_lt _ (by unfold modulus; positivity)

theorem rootBlock (y : ℕ) (P : Finset α)
    (f : α → Fin (codes y).length → Fin Q) (scale : ℝ) (hQ : 0 < Q)
    (A U : α → Fin Q → ℤ)
    (hu : ∀ p ∈ P, ∀ u, ¬ (3:ℤ) ∣ U p u)
    (hz : ∀ p ∈ P, ∀ i, (modulus y : ℤ) ∣
      A p (f p i) + U p (f p i) * ((codes y).get i : ℤ)) :
    (∑ u, (scale * Q / 216 * ∑ p ∈ P, hits (f p) u)^2) / Q ≤
      (scale * P.card)^2 * (Q / (modulus y : ℝ)) * factor3 y := by
  apply blockMoment y P f scale hQ
  intro p hp i j he
  have hi := hz p hp i
  rw [he] at hi
  have hd := dvd_sub hi (hz p hp j)
  rw [add_sub_add_left_eq_sub, ← mul_sub] at hd
  have hp3 : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have cop : IsCoprime (modulus y : ℤ) (U p (f p j)) := by
    have hh := hp3.coprime_iff_not_dvd.mpr (hu p hp (f p j))
    unfold modulus
    push_cast
    exact (show IsCoprime ((3:ℤ)^4) _ from hh.pow_left).mul_left hh.pow_left
  have hm := cop.dvd_of_dvd_mul_left hd
  have h1 := code_lt y i
  have h2 := code_lt y j
  have b : ((codes y).get j : ℤ) ≡ ((codes y).get i : ℤ) [ZMOD (modulus y : ℤ)] :=
    Int.modEq_iff_dvd.mpr hm
  unfold Int.ModEq at b
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at b
  omega

theorem chain (y r : ℕ) (M : ℕ → ℝ) (extra : ℕ → ℕ)
    (h0 : 0 ≤ M 0)
    (step : ∀ i < r, M (i+1) ≤ M i * (3:ℝ)^(extra i) * factor3 (y+i)) :
    M r ^ 3 ≤ (M 0)^3 * (3:ℝ)^(3 * ∑ i ∈ range r, extra i) *
      (3:ℝ)^(820*(r/729+1)) := by
  have h : M r ≤ M 0 * (3:ℝ)^(∑ i ∈ range r, extra i) * window y r := by
    induction r with
    | zero => simp [window]
    | succ r ih =>
      have b := ih fun i hi => step i (by omega)
      refine (step r (by omega)).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right b (by positivity))
        (zero_le_one.trans (one_factor _))).trans ?_
      unfold window
      rw [sum_range_succ, prod_range_succ, pow_add]
      exact le_of_eq (by ring)
  have up := (show Odd 3 by decide).pow_le_pow.mpr h
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm _ 3] at up
  exact up.trans (mul_le_mul_of_nonneg_left (window_power y r) (by positivity))

def children (y e : ℕ) := modulus y * 3^e

structure ParentData (l : List ℕ) (q N : ℕ) where
  P : Finset ℕ
  f : ℕ → Fin l.length → Fin N
  scale : ℝ
  weight : ℝ
  hw : 0 ≤ weight
  A : ℕ → Fin N → ℤ
  U : ℕ → Fin N → ℤ
  hu : ∀ p ∈ P, ∀ u, ¬ (3:ℤ) ∣ U p u
  hz : ∀ p ∈ P, ∀ i, (q : ℤ) ∣
      A p (f p i) + U p (f p i) * (l.get i : ℤ)

abbrev Parent (y e : ℕ) := ParentData (codes y) (modulus y) (children y e)
variable {y e : ℕ}
def before (B : Parent y e) := B.weight * (B.scale * B.P.card)^2
def after (B : Parent y e) := B.weight *
  ((∑ u, (B.scale * children y e / 216 * ∑ p ∈ B.P, hits (B.f p) u)^2) / (children y e : ℝ))

lemma localStep (B : Parent y e) :
    after B ≤ before B * (3:ℝ)^e * factor3 y := by
  have hm : 0 < modulus y := by unfold modulus; positivity
  have hp : 0 < children y e := by unfold children; positivity
  have h := rootBlock y B.P B.f B.scale hp B.A B.U B.hu B.hz
  have he : (children y e : ℝ) / modulus y = 3^e := by
    unfold children
    push_cast
    rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  rw [he] at h
  unfold before after
  rw [mul_assoc B.weight, mul_assoc B.weight]
  exact mul_le_mul_of_nonneg_left h B.hw

theorem blockChain (y r b L : ℕ) (M : ℕ → ℝ) (extra : ℕ → ℕ)
    (hn : 0 ≤ M r) (h0 : 0 ≤ M 0) (hi : M 0 ≤ 3^(10*b))
    (hlen : 9*r ≤ 2*(L+b)) (hex : 162*(∑ i ∈ range r, extra i) ≤ r+162*b)
    (cells : ∀ i < r, ∃ l : List (Parent (y+i) (extra i)),
      M i = (l.map before).sum ∧ M (i+1) = (l.map after).sum) :
    M r ^ 30000 ≤ (3:ℝ)^(2541*L+360000*b+8220000) := by
  have step : ∀ i < r, M (i+1) ≤ M i * (3:ℝ)^(extra i) * factor3 (y+i) := by
    intro i hi'
    obtain ⟨l,hl,hr⟩ := cells i hi'
    rw [hl,hr]
    clear hl hr
    induction l with
    | nil => simp
    | cons B l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact add_le_add (localStep B) ih
  have h := chain y r M extra h0 step
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hi 3) (by positivity)) (by positivity))
  rw [← pow_mul, ← pow_add, ← pow_add] at h'
  have u := pow_le_pow_left₀ (pow_nonneg hn 3) h' 10000
  rw [← pow_mul,← pow_mul] at u
  exact u.trans (pow_le_pow_right₀ (by norm_num) (by omega))

end

def order3 (y : ℕ) : Fin (codes y).length ≃ Draw 3 :=
  (indexEquiv _ _ (enumerate (9*y) (modulus y))).choose

lemma order_spec (y : ℕ) (i : Fin (codes y).length) :
    (codes y).get i = blockValue (9*y) (order3 y i) % modulus y :=
  (indexEquiv _ _ (enumerate (9*y) (modulus y))).choose_spec i

def depth (y e : ℕ) := 4 + band (y%729) + e
lemma size_child (y e : ℕ) : children y e = 3^depth y e := by
  unfold children modulus depth
  rw [pow_add,pow_add]
  rfl

lemma divides8 (y : ℕ) : modulus y ∣ 3^8 := by
  unfold modulus band
  split_ifs <;> decide

lemma code_mod {w y : ℕ} (hw : w ≡ 3*y [MOD 3^8]) (i : Fin (codes y).length) :
    (modulus y : ℤ) ∣ valA w (order3 y i) - ((codes y).get i : ℤ) := by
  have hv := val_mod (order3 y i) hw
  have hm : (modulus y : ℤ) ∣ (3:ℤ)^8 := by exact_mod_cast divides8 y
  rw [← sub_add_sub_cancel _ (valA (3*y) (order3 y i))]
  refine dvd_add (hm.trans hv) ?_
  rw [valTriple,show 3*(3*y)=9*y by omega, order_spec]
  exact Nat.modEq_iff_dvd.mp (Nat.mod_modEq _ _)

structure Base (a s L y : ℕ) : Prop where
  small : a < 3^L
  high : 8 ≤ L
  digit : (a:ℤ) ≡ 6 [ZMOD 9]
  align : a+s ≡ 3*y [MOD 3^8]
  cap : Caps 3 a s L
  level : rowVal 3 a s + 2 = L

variable {a s L y e : ℕ}
lemma Base.unit (B : Base a s L y) {N : ℕ} (u : Fin N) :
    ∃ v : ℤ, mult s (point a L u) = (3:ℤ)^L*v ∧ ¬ (3:ℤ) ∣ v := by
  have h := at_point a L u
  apply mult_exact
  · have h9 : point a L u ≡ a [MOD 9] :=
      h.of_dvd (show 3^2 ∣ 3^L from pow_dvd_pow _ (by have := B.high;omega))
    exact (show (point a L u:ℤ) ≡ (a:ℤ) [ZMOD 9] from
      Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h9)).trans B.digit
  · rw [sameV h le_rfl B.cap,B.level]

lemma prefix_iff (B : Base a s L y) (p : Draw s) {r : ℕ} (d : Draw r) :
    passes (Fin.append p d) a L ↔ passes p a L := by
  obtain ⟨v,hv,_⟩ := mult_exact B.digit B.level
  unfold passes
  rw [append_eq,← mult.eq_def,hv]
  exact dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma unique_child (B : Base a s L y) (p : Draw s) (hp : passes p a L)
    {r : ℕ} (d : Draw r) (e : ℕ) :
    ∃! u : Fin (children y e), passes (Fin.append p d) (point a L u) (L+depth y e) := by
  let D := Fin.append p d
  obtain ⟨x,hx,uniq⟩ := root_unique (selected D) (L+depth y e)
  have ha := (prefix_iff B p d).mpr hp
  have hxa : x.val ≡ a [MOD 3^L] := by
    apply Nat.modEq_iff_dvd.mpr
    have hd := (isometry (selected D) x.val a L).mp
      (dvd_sub ha ((pow_dvd_pow (3:ℤ) (Nat.le_add_right L (depth y e))).trans hx))
    exact_mod_cast hd
  have hx' := x.isLt
  conv at hx' => rhs; rw [pow_add,← size_child]
  let u : Fin (children y e) := ⟨x.val / 3^L,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];exact hx')⟩
  have eq : point a L u = x.val := by
    have z := Nat.mod_add_div x.val (3^L)
    rw [show x.val % 3^L = a from (show x.val % 3^L = a % 3^L from hxa).trans (Nat.mod_eq_of_lt B.small)] at z
    exact z
  refine ⟨u,by dsimp only; rw [eq];exact hx,?_⟩
  intro v hv
  have lt : point a L v < 3^(L+depth y e) := by
    rw [pow_add,← size_child]
    have t := Nat.mul_le_mul_left (3^L) v.isLt
    rw [Nat.mul_succ] at t
    unfold point
    have := B.small
    omega
  have z : point a L v = x.val := congrArg Fin.val (uniq ⟨_,lt⟩ hv)
  rw [← eq] at z
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^L) (Nat.add_left_cancel z))

lemma affine (B : Base a s L y) (p : Draw s) (hp : passes p a L)
    (i : Fin (codes y).length) (u : Fin (children y e))
    (hz : passes (Fin.append p (order3 y i)) (point a L u) (L+depth y e))
    (v : ℤ) (hv : mult s (point a L u) = (3:ℤ)^L*v) :
    (modulus y : ℤ) ∣ equation (selected p) (point a L u) / (3:ℤ)^L +
      v*((codes y).get i : ℤ) := by
  let w := point a L u
  have hw : w ≡ a [MOD 3^L] := at_point a L u
  have hpa : (3:ℤ)^L ∣ equation (selected p) w := (pass_iff p w hw).mpr hp
  have align : w+s ≡ 3*y [MOD 3^8] :=
    ((hw.of_dvd (pow_dvd_pow _ B.high)).add_right s).trans B.align
  have dh : (modulus y : ℤ) ∣ (3:ℤ)^depth y e := by
    exact_mod_cast (show modulus y ∣ 3^depth y e by rw [← size_child]; exact dvd_mul_right _ _)
  have z := (mul_dvd_mul (dvd_refl ((3:ℤ)^L)) dh)
  rw [← pow_add] at z
  have z' := z.trans hz
  rw [append_eq,← mult.eq_def,hv] at z'
  let A := equation (selected p) w / (3:ℤ)^L
  have hA : equation (selected p) w = (3:ℤ)^L * A :=
    (Int.mul_ediv_cancel' hpa).symm
  change _ ∣ equation (selected p) w + (3:ℤ)^L*v*valA (w+s) (order3 y i) at z'
  rw [hA,mul_assoc,← mul_add] at z'
  have h' := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^L ≠ 0)).mp z'
  have t := dvd_sub h' (dvd_mul_of_dvd_right (code_mod align i) v)
  rw [mul_sub,← sub_add,add_sub_cancel_right] at t
  exact t

open scoped Classical
def slot (B : Base a s L y) (e : ℕ) (p : Draw s) (i : Fin (codes y).length) :
    Fin (children y e) :=
  if h : passes p a L then (unique_child B p h (order3 y i) e).exists.choose
  else ⟨0,by rw [size_child];positivity⟩

lemma slot_spec (B : Base a s L y) (e : ℕ) (p : Draw s) (hp : passes p a L)
    (i : Fin (codes y).length) :
    passes (Fin.append p (order3 y i)) (point a L (slot B e p i)) (L+depth y e) := by
  unfold slot
  rw [dif_pos hp]
  exact (unique_child B p hp (order3 y i) e).exists.choose_spec

def actual (B : Base a s L y) (e : ℕ) (wt : ℝ) (hw : 0 ≤ wt) : Parent y e where
  P := (good s a L).image label
  f := fun n => slot B e (decode s n)
  scale := (3:ℝ)^L/6^s
  weight := wt
  hw := hw
  A := fun n u => equation (selected (decode s n)) (point a L u) / (3:ℤ)^L
  U := fun _ u => (B.unit u).choose
  hu := fun _ _ u => (B.unit u).choose_spec.2
  hz := by
    intro n hn i
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have h := (mem_filter.mp hp).2
    simp only [decode_label]
    exact affine B p h i _ (slot_spec B e p h i) _ (B.unit _).choose_spec.1

lemma before_actual (B : Base a s L y) (e : ℕ) (wt : ℝ) (hw : 0 ≤ wt) :
    before (actual B e wt hw) = wt * (rho s L a)^2 := by
  simp only [before,actual,rho,card_image_of_injective _ (label_inj s)]

lemma pass_down (B : Base a s L y) (p : Draw s) (d : Draw 3)
    (u : Fin (children y e)) (h : passes (Fin.append p d) (point a L u) (L+depth y e)) :
    passes p a L :=
  (prefix_iff B p d).mp ((pass_iff _ _ (at_point a L u)).mp
    ((pow_dvd_pow (3:ℤ) (Nat.le_add_right L (depth y e))).trans h))

lemma slot_iff (B : Base a s L y) (p : Draw s) (hp : passes p a L)
    (u : Fin (children y e)) (i : Fin (codes y).length) :
    slot B e p i = u ↔ passes (Fin.append p (order3 y i)) (point a L u) (L+depth y e) := by
  have h := slot_spec B e p hp i
  exact ⟨fun eq => eq ▸ h,fun hu => (unique_child B p hp (order3 y i) e).unique h hu⟩

lemma actual_count (B : Base a s L y) (wt : ℝ) (hw : 0 ≤ wt) (u : Fin (children y e)) :
    ∑ n ∈ (actual B e wt hw).P, hits ((actual B e wt hw).f n) u =
    ((good (s+3) (point a L u) (L+depth y e)).card : ℝ) := by
  let T (d : Draw (s+3)) : ℝ :=
    if passes d (point a L u) (L+depth y e) then 1 else 0
  have ht : ((good (s+3) (point a L u) (L+depth y e)).card : ℝ) = ∑ d, T d := by
    unfold T good
    rw [sum_boole]
  rw [ht,← Equiv.sum_comp (Fin.appendEquiv s 3) T,Fintype.sum_prod_type]
  change _ = ∑ p : Draw s, ∑ d : Draw 3, T (Fin.append p d)
  simp only [actual,sum_image (label_inj s).injOn,decode_label]
  refine Eq.trans ?_ (sum_subset (filter_subset (fun p => passes p a L) univ) ?_)
  · refine sum_congr rfl fun p hp => ?_
    rw [← Equiv.sum_comp (order3 y) (fun d => T (Fin.append p d))]
    unfold hits
    refine sum_congr rfl fun i _ => ?_
    simp only [T,slot_iff B p (mem_filter.mp hp).2 u i]
  · intro p hp hbad
    refine sum_eq_zero fun d _ => if_neg fun h => hbad (mem_filter.mpr ⟨hp,pass_down B p d u h⟩)

lemma after_actual (B : Base a s L y) (e : ℕ) (wt : ℝ) (hw : 0 ≤ wt) :
    after (actual B e wt hw) = wt *
    ((∑ u : Fin (children y e), (rho (s+3) (L+depth y e) (point a L u))^2) /
      (children y e : ℝ)) := by
  unfold after
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [actual_count]
  have h : (children y e : ℝ) = 3^depth y e := by exact_mod_cast size_child y e
  change ((3:ℝ)^L/6^s * ↑(children y e)/216 * _)^2 = _
  unfold rho
  rw [h,pow_add,pow_add]
  ring

theorem density_step (B : Base a s L y) (e : ℕ) :
    (∑ u : Fin (children y e), (rho (s+3) (L+depth y e) (point a L u))^2) /
      (children y e : ℝ) ≤ (rho s L a)^2 * (3:ℝ)^e * factor3 y := by
  have h := localStep (actual B e 1 zero_le_one)
  rw [after_actual,before_actual,one_mul,one_mul] at h
  exact h

end
end Erdos404.Three.Eighth
