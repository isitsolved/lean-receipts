import CapJet101

/-!
# From finite weighted slices to the fixed-slope pair limit

All offset probes are evaluated on actual finite View/Prepared
instances. The angular averaging uses the anchor identity and
a relative error against the anchor integrand, not a bound on
individual nonselected line-array masses.
-/
namespace CapAverage101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101

variable {R H V I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {x y t b e d : R}

theorem sum_error (l : List H) {f g : H → R} (h : ∀ a ∈ l, Box (g a) (f a)) :
    Box (mass l g) (mass l f) := by
  induction l with
  | nil => rw [mass_nil,mass_nil]; unfold Box; grind
  | cons i l ih =>
    have := h i List.mem_cons_self
    have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [mass_cons,mass_cons]
    unfold Box at *
    grind

def pay (l : List H) (k f : H → R) := mass l fun u => k u*f u

theorem compare_mass (l : List H) {k f g s : H → R} {e t d b : R}
    (hk : ∀ u ∈ l, 0 ≤ k u)
    (h : ∀ u ∈ l, 0 < k u →
      Box (e*t*g u) (f u-s u*b-t*d*g u)) :
    Box (e*t*pay l k g) (pay l k f-pay l k s*b-t*d*pay l k g) := by
  have hh (u : H) (hu : u ∈ l) :
      Box (e*t*(k u*g u)) (k u*f u-k u*s u*b-t*d*(k u*g u)) := by
    by_cases hx : 0 < k u
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (h u hu hx).1 (hk u hu)
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (h u hu hx).2 (hk u hu)
      unfold Box
      grind
    · have he : k u=0 := by have := hk u hu; grind
      rw [he]
      unfold Box
      grind
  have := sum_error _ hh
  rw [mass_mul,mass_sub,mass_sub,mass_mul_right,mass_mul] at this
  exact this

theorem relative {X Y A F S H₀ : R}
    (ha : 0 < A) (ht : 0 < t) (ht' : t ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (h₁ : Box (e*t*A) (X-F)) (h₂ : Box (e*t*A) (A-H₀))
    (h₃ : Box (e*t*H₀) (F-S*b-t*d*H₀))
    (h₄ : Y*(t*A)=X-S*b) :
    Box (e*(4+d*d)) (Y-d) := by
  have hp := OrderedRing.mul_pos ht ha
  have h₅ := mul_le he (by grind : 0 ≤ t) he' ht'
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right h₅ (by grind : 0 ≤ A)
  have h₇ : H₀ ≤ 2*A := by unfold Box at h₂; grind
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_left h₇
    (OrderedRing.mul_nonneg he (by grind : 0 ≤ t))
  have h₉ := box_mul (scalar_box d) h₂
  have h₁₀ := box_mul (by unfold Box; grind : Box 1 t) h₉
  unfold Box at *
  constructor <;> apply le_mul_cancel hp <;> grind

variable {η A : R} {D m m₀ : Nat} {i j : Role}

structure Batch (V I R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (η A : R) (D m m₀ : Nat) where
  v : View V I R η A D m m₀
  p : Prepared v
  root : Tag
  L : Tag → R
  G : Tag → R
  future : Futures (counts p) p.E (tileScore p) L G
  populated : 0 < counts p root
  c : R×R
  depth : R
  inside : Inside depth c
  H : Role → R → R
  lip : ∀ i, Slope (H i) 1
  nonneg : ∀ i t, 0 ≤ H i t
  test : Role → Probe R → R → R
  active : ∀ i, 0 < response p root c i (H i) (test i none)
  scale : R
  positive : 0 < scale
  bounded : scale ≤ 1

namespace Batch

variable (S : Batch V I R η A D m m₀)

noncomputable def read (i : Role) (u : Probe R) :=
  response S.p S.root S.c i (S.H i) (S.test i u)

noncomputable def den (i j : Role) := S.read i none*S.read j none

noncomputable def ratio (i : Role) (u : Probe R) := S.read i u / S.read i none

noncomputable def ids (i j : Role) :=
  pairs S.v.input.s η S.v.z S.v.X S.v.Y (Half (tile S.p.J 0 S.root)) i j

def weight (i j : Role) (w : V×V) := S.H i (S.v.X w.1)*S.H j (S.v.X w.2)

noncomputable def projected (i j : Role) (u v : Probe R) (w : V×V) :=
  mean (tileAtoms S.p S.root) (fun t =>
    let z := norm (tile S.p.J 0 S.root) (S.v.pt t)
    S.test i u (proj (S.v.X w.1) z-proj (S.v.X w.1) S.c)*
    S.test j v (proj (S.v.X w.2) z-proj (S.v.X w.2) S.c))

noncomputable def avg (i j : Role) (u v : Probe R) :=
  pay (S.ids i j) (S.weight i j) (S.projected i j u v)

noncomputable def correction (i j : Role) (J : V×V → R) :=
  pay (S.ids i j) (S.weight i j) J / S.den i j

theorem weight_pos (i j : Role) (w : V×V) : 0 ≤ S.weight i j w :=
  OrderedRing.mul_nonneg (S.nonneg i _) (S.nonneg j _)

theorem den_pos (i j : Role) : 0 < S.den i j :=
  OrderedRing.mul_pos (S.active i) (S.active j)

theorem anchor_id (i : Role) : S.ratio i none=1 := by
  have h : S.read i none≠0 := by have : 0 < S.read i none := S.active i; grind
  unfold ratio
  rw [Field.div_eq_mul_inv,Field.mul_inv_cancel h]

theorem baseline (i j : Role) (u v : Probe R) :
    CapSlice101.baseline S.p S.root i j (tube (S.H i) (S.test i u) S.c)
      (tube (S.H j) (S.test j v) S.c)=S.avg i j u v := by
  unfold CapSlice101.baseline avg pay
  apply mass_congr
  intro w _
  unfold mean projected
  simp only [mean,Field.div_eq_mul_inv]
  rw [← Semiring.mul_assoc,← mass_mul]
  congr 1
  apply mass_congr
  intro t _
  unfold kernel tube weight
  grind

def Allowed (i : Role) (u : Probe R) (M : R) :=
  Shape (S.test i u) M ∧ ∀ x, S.test i u x≠0 → Box (η*S.depth) x

noncomputable def cost (M : R) :=
  let U := 2*(5*M)*(5*M)
  18*U*U*counts S.p S.root*S.G S.root

def Accurate (i j : Role) (u v : Probe R) (e : R) :=
  ∃ M, S.Allowed i u M ∧ S.Allowed j v M ∧
    S.cost M ≤ (e*S.scale*S.den i j)*(e*S.scale*S.den i j)

theorem accurate_bound (ha : Accumulates R) (hb : Before i j)
    {u v : Probe R} (he : 0 < e) (hh : S.Accurate i j u v e) :
    Box (e*S.scale*S.den i j) (S.read i u*S.read j v-S.avg i j u v) := by
  obtain ⟨M,hu,hv,hcost⟩ := hh
  have h₁ := empirical ha S.future hb S.inside S.populated (S.lip i) hu.1 hu.2
    (S.lip j) hv.1 hv.2
  rw [S.baseline,show (5:R)*1=5 by grind] at h₁
  let x := S.read i u*S.read j v-S.avg i j u v
  have h₂ : x*x ≤ S.cost M := h₁
  have h₃ := OrderedRing.mul_pos (OrderedRing.mul_pos he S.positive) (S.den_pos i j)
  let y := e*S.scale*S.den i j
  change Box y x
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (by grind : 0 < -x-y) (by grind : 0 < -x+y)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (by grind : 0 < x-y) (by grind : 0 < x+y)
    grind

noncomputable def result (i j : Role) (u v : Probe R) (J : V×V → R) :=
  (S.ratio i u*S.ratio j v-S.correction i j J*integral u*integral v)/S.scale

theorem result_id (i j : Role) (u v : Probe R) (J : V×V → R) :
    S.result i j u v J*(S.scale*S.den i j) =
    S.read i u*S.read j v-pay (S.ids i j) (S.weight i j) J*(integral u*integral v) := by
  let z := S.ratio i u*S.ratio j v-S.correction i j J*integral u*integral v
  have h₁ : S.result i j u v J*S.scale=z := Field.div_mul_cancel
    (by have := S.positive; grind)
  have h₂ : S.correction i j J*S.den i j=pay (S.ids i j) (S.weight i j) J :=
    Field.div_mul_cancel (by have := S.den_pos i j; grind)
  have h₃ : S.ratio i u*S.read i none=S.read i u :=
    Field.div_mul_cancel (by have : 0 < S.read i none := S.active i; grind)
  have h₄ : S.ratio j v*S.read j none=S.read j v :=
    Field.div_mul_cancel (by have : 0 < S.read j none := S.active j; grind)
  have h₅ : S.ratio i u*S.ratio j v*S.den i j=S.read i u*S.read j v := by
    rw [← h₃,← h₄]
    unfold den
    grind
  rw [← Semiring.mul_assoc,h₁]
  unfold z
  rw [← h₂,← h₅]
  grind

def LocalTest (i j : Role) (u v : Probe R) (J : V×V → R) (e d : R) :=
  ∀ w ∈ S.ids i j, 0 < S.weight i j w →
    Box (e*S.scale*S.projected i j none none w)
      (S.projected i j u v w-J w*(integral u*integral v)-S.scale*d*S.projected i j none none w)

theorem relative_bound (ha : Accumulates R) (hb : Before i j)
    {u v : Probe R} {J : V×V → R} (he : 0 < e) (he' : e ≤ 1)
    (hu : S.Accurate i j u v e) (h₀ : S.Accurate i j none none e)
    (hl : S.LocalTest i j u v J e d) :
    Box (e*(4+d*d)) (S.result i j u v J-d) :=
  relative (S.den_pos i j) S.positive S.bounded (by grind) he'
    (S.accurate_bound ha hb he hu) (S.accurate_bound ha hb he h₀)
    (compare_mass _ (fun w _ => S.weight_pos i j w) hl) (S.result_id i j u v J)

end Batch

variable (s : Nat → Batch V I R η A D m m₀)

noncomputable def responses (i : Role) : Responses R := fun u n => (s n).ratio i u

theorem normal (i : Role) : Normal (responses s i) :=
  fun n => (s n).anchor_id i

def OftenAccurate (i j : Role) (r : R) :=
  ∀ u v, fits r u → fits r v → ∀ e : R, 0 < e →
    ∃ N, ∀ n, N ≤ n → (s n).Accurate i j u v e

def PositionLimit (i j : Role) (r : R) (J : Nat → V×V → R)
    (P : Probe R → Probe R → R) :=
  ∃ g : R, 0 < g ∧ ∀ u v, fits r u → fits r v → ∀ e : R, 0 < e →
    ∃ N, ∀ n, N ≤ n → ∀ w ∈ (s n).ids i j, 0 < (s n).weight i j w →
      Box e ((s n).projected i j none none w-g) ∧
      Box e (((s n).projected i j u v w-J n w*(integral u*integral v))/
        (s n).scale-P u v*g)

theorem scalar_relative {g f c t e δ : R} (hg : 0 < g) (ht : 0 < t)
    (he : 0 < e) (he' : e ≤ 1) (hd : δ*(2*(2+d*d)) ≤ e*g)
    (h₁ : Box δ (c-g)) (h₂ : Box δ (f/t-d*g)) :
    Box (e*t*c) (f-t*d*c) := by
  have hd' : 0 ≤ δ := by unfold Box at h₁; grind
  have hs := OrderedRing.mul_nonneg hd' (sq_nonneg d)
  have h₃ := box_mul (scalar_box d) h₁
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right he' (by grind : 0 ≤ g)
  have h₅ : g ≤ 2*c := by unfold Box at h₁; grind
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left h₅ (by grind : 0 ≤ e)
  have h₇ : Box (e*c) (f/t-d*c) := by unfold Box at *; grind
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right h₇.1 (by grind : 0 ≤ t)
  have h₉ := OrderedRing.mul_le_mul_of_nonneg_right h₇.2 (by grind : 0 ≤ t)
  have := Field.div_mul_cancel (x := f) (by grind : t ≠ 0)
  unfold Box
  grind

theorem to_limit_pair (ha : Accumulates R) (hb : Before i j)
    {r : R} {J : Nat → V×V → R} {P : Probe R → Probe R → R}
    (hh : OftenAccurate s i j r) (hp : PositionLimit s i j r J P) :
    LimitPair r (fun n => (s n).scale) (fun n => (s n).correction i j (J n))
      (responses s i) (responses s j) P := by
  obtain ⟨g,hg,hg'⟩ := hp
  intro u v hu hv ε he
  let d := P u v
  obtain ⟨e,he₀,he₁,he₂⟩ := arbitrarily_small (by grind : (0:R) < 1) ε he (4+d*d)
  obtain ⟨δ,hd₀,_,hd₁⟩ := arbitrarily_small hg e he₀ (2*(2+d*d))
  obtain ⟨N,hN⟩ := hh u v hu hv e he₀
  obtain ⟨N',hN'⟩ := hh none none True.intro True.intro e he₀
  obtain ⟨M,hM⟩ := hg' u v hu hv δ hd₀
  refine ⟨N+N'+M,?_⟩
  intro n hn
  have htest : (s n).LocalTest i j u v (J n) e d := by
    intro w hw hw'
    obtain ⟨h₁,h₂⟩ := hM n (by omega) w hw hw'
    exact scalar_relative hg (s n).positive he₀ he₁ hd₁ h₁ h₂
  have hs := (s n).relative_bound ha hb he₀ he₁ (hN n (by omega)) (hN' n (by omega)) htest
  change Box ε ((s n).result i j u v (J n)-d)
  unfold Box at hs ⊢
  grind

theorem to_positive_pair (ha : Accumulates R) (hb : Before i j)
    {r : R} {P : Probe R → Probe R → R} (hscale : ∀ n, (s n).scale=1)
    (hh : OftenAccurate s i j r) (hp : PositionLimit s i j r (fun _ _ => 0) P) :
    PositivePair r (responses s i) (responses s j) P := by
  have h := to_limit_pair s ha hb hh hp
  intro u v hu hv
  apply (h _ _ hu hv).congr
  intro n
  have hz : (s n).correction i j (fun _ => 0)=0 := by
    unfold Batch.correction pay
    rw [mass_congr _ (g := fun _ => (0:R)) (fun _ _ => by grind),mass_zero]
    grind
  unfold jet
  dsimp only
  rw [hscale n,hz]
  grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem positive_flip {r : R} {F G : Responses R} {P : Probe R → Probe R → R}
    (h : PositivePair r F G P) : PositivePair r G F (fun u v => P v u) := by
  intro u v hu hv
  exact (h v u hv hu).congr (fun _ => by grind)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem limit_flip {r : R} {F G : Responses R} {P : Probe R → Probe R → R}
    {t b : Nat → R} (h : LimitPair r t b F G P) :
    LimitPair r t b G F (fun u v => P v u) := by
  intro u v hu hv
  exact (h v u hv hu).congr (fun _ => by unfold jet; grind)

end CapAverage101

#print axioms CapAverage101.relative
#print axioms CapAverage101.Batch.baseline
#print axioms CapAverage101.Batch.accurate_bound
#print axioms CapAverage101.Batch.relative_bound
#print axioms CapAverage101.scalar_relative
#print axioms CapAverage101.to_limit_pair
#print axioms CapAverage101.to_positive_pair
#print axioms CapAverage101.positive_flip
#print axioms CapAverage101.limit_flip
