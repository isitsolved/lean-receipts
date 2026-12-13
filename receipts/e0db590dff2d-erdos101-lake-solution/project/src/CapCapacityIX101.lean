import CapArcIX101

/- Capacity from flag sparsity. A compact limit of greedy normalized
charts chooses a fixed elimination schedule, then a backward weighted
count of live dimensions absorbs every possibly tiny pivot. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {V : List α} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w b : R} {n m p : Nat} {L : (γ → R) → γ → R} {H : List (γ → R)} {Y : α → List (γ → R)}

variable {l J : List γ} {F : γ → γ → R} {q : γ → R}

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)

open CapJet101 (Tends tend_const)
open CapChart101 (Box)
open CapShift101 (halve width width_pos)
open CapWide101 (Accumulates)
open CapOrder101 (Complete)
open CapSequential101 (After reindex)
variable {f g : Nat → R}


variable {L' : Nat → (γ → R) → γ → R} {Q : Nat → γ → R} {C : Nat → γ → γ → R}
  {Z : ClusterRows α γ R}


omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem pow_comp (x : R) (n p : Nat) : (x^n)^p=x^(p*n) := by
  induction p with
  | zero => rw [Nat.zero_mul]; grind
  | succ p ih => rw [Semiring.pow_succ,ih,Nat.succ_mul,Semiring.pow_add]

theorem absorb_pivot {c d r q F P P' : R} {N T U m p : Nat}
    (hc : 0<c) (hP' : 0≤P') (hq : 0≤q) (hqr : q≤r)
    (hle : U≤T) (old : p*T≤N*(m+1)) (new : p*U≤N*m)
    (gain : c*q^(T-U)*P'≤P) (tail : d*F^N ≤ q^(N*m-p*U)*(P')^p) :
    (c^p*d)*(q*F)^N ≤ r^(N*(m+1)-p*T)*P^p := by
  have he : N+(N*m-p*U)=(N*(m+1)-p*T)+p*(T-U) := by
    rw [Nat.mul_succ] at old
    rw [Nat.mul_succ,Nat.mul_sub]
    have hu := Nat.mul_le_mul_left p hle
    omega
  have pos : 0≤c*q^(T-U)*P' :=
    mul_nonneg (mul_nonneg (by grind) (pow_nn hq _)) hP'
  have step := mul_both (pow_nn hq (N*(m+1)-p*T)) (pow_nn pos p)
    (pow_mono hq hqr _) (pow_mono pos gain p)
  calc
    _ = c^p*q^N*(d*F^N) := by rw [CommSemiring.mul_pow]; grind
    _ ≤ c^p*q^N*(q^(N*m-p*U)*(P')^p) :=
      mul_le_mul_of_nonneg_left tail (mul_nonneg (pow_nn (by grind) _) (pow_nn hq _))
    _ = c^p*q^(N+(N*m-p*U))*(P')^p := by rw [Semiring.pow_add]; grind
    _ = q^(N*(m+1)-p*T)*(c*q^(T-U)*P')^p := by
      rw [he,Semiring.pow_add,CommSemiring.mul_pow,CommSemiring.mul_pow,pow_comp]
      grind
    _ ≤ _ := step

/-- Flag sparsity only uses kernel subspaces of independent partial row
charts. U can be any independent list in the indicated intersection. -/
def FlagSparse (t : List γ) (V : List α) (Y : α → List (γ → R)) (p : Nat) :=
  ∀ J : List γ, J.Perm t → ∀ F : γ → γ → R, Triangular J F →
    ∀ l r : List γ, l++r=J → ∀ U : α → List (γ → R),
    (∀ i∈V, 0<vol t (U i) ∧
      ∀ x∈U i, InSpan t (Y i) x ∧ ∀ j∈l, dot t (F j) x=0) →
    p*mass V (fun i => (U i).length) ≤ V.length*r.length

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem population_bound (bad : BadSequence t V Y p J L' Q C F)
    (sat : FlagSparse t V Y p)
    {r : List γ} (split : l++r=J) (ready : ∀ i∈V, Prepared t (Y i) F l (Z i)) :
    p*population V Z ≤ V.length*r.length := by
  let U := fun i => (Z i).map Arc.target
  have valid : ∀ i∈V, 0<vol t (U i) ∧
      ∀ x∈U i, InSpan t (Y i) x ∧ ∀ j∈l, dot t (F j) x=0 := by
    intro i hi
    have hh := ready i hi
    refine ⟨hh.positive,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨hh.spans _ hy,hh.vanishes _ hy⟩
  have result := sat J (bad.pivot 0).order F bad.tri l r split U valid
  simpa only [population,U,List.length_map] using result

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem empty_product (t : List γ) (L' : Nat → (γ → R) → γ → R) (n : Nat)
    (hz : population V Z=0) : familyProduct t V L' n Z=1 := by
  have he : ∀ i∈V, imageVol t L' n (Z i)=1 := by
    intro i hi
    have hlen := mass_elem hi (fun j => (Z j).length)
    unfold population at hz
    have h0 : Z i=[] := List.length_eq_zero_iff.mp (by omega)
    rw [imageVol,h0,List.map_nil,List.map_nil,vol_nil]
  unfold familyProduct
  rw [fp_congr he,fp_K]
  induction V.length with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ,ih]; grind


theorem capacity_tail (bad : BadSequence t V Y p J L' Q C F)
    (sat : FlagSparse t V Y p) (hp : 0<p)
    {r : List γ} (split : l++r=J)
    (ready : ∀ i∈V, Prepared t (Y i) F l (Z i))
    {w : Nat → R} (high : ∀ n, ∀ j∈r, Q n j ≤ w n) :
    ∃ d : R, 0<d ∧ ∃ N, ∀ n, N≤n →
      d*(fp r (Q n))^V.length ≤
        (w n)^(V.length*r.length-p*population V Z)*(familyProduct t V L' n Z)^p := by
  induction r generalizing l Z w with
  | nil =>
    have h0 : population V Z=0 := by
      have h := population_bound bad sat split ready
      rw [List.length_nil,Nat.mul_zero] at h
      exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left (by simpa using h : p*population V Z≤p*0) hp)
    refine ⟨1,by grind,0,?_⟩
    intro n _
    rw [empty_product t L' n h0,fp_nil,List.length_nil,Nat.mul_zero,Nat.zero_sub]
    have one : ∀ k : Nat, (1:R)^k=1 := by
      intro k; induction k with
      | zero => grind
      | succ k ih => rw [Semiring.pow_succ,ih]; grind
    rw [one,one]
    grind
  | cons j r ih =>
    have hj : j∈J := by rw [←split]; simp
    have next : (l++[j])++r=J := by simpa using split
    have dec : ∀ n, ∀ i∈r, Q n i ≤ Q n j := by
      intro n
      have h := (bad.pivot n).decreasing
      rw [←split] at h
      exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
    obtain ⟨Z',c,hprep,le,hc,M,hM⟩ := advance_all bad hj ready
    obtain ⟨d,hd,N,hN⟩ := ih next hprep (w:=fun n => Q n j) dec
    have old := population_bound bad sat split ready
    have new := population_bound bad sat next hprep
    rw [List.length_cons] at old
    refine ⟨c^p*d,mul_pos (pow_pos hc _) hd,N+M,?_⟩
    intro n hn
    have hP : 0≤familyProduct t V L' n Z' := fp_nn (fun _ _ => vol_nonneg _ _)
    have hq := ((bad.pivot n).positive j hj).1
    rw [List.length_cons,fp_cons]
    exact absorb_pivot hc hP (by grind : 0≤Q n j) (high n j (by simp))
      le old new (hM n (by omega)) (hN n (by omega))

theorem positive_capacity (ha : Accumulates R) (hc : Complete R)
    (nd : t.Nodup) (hv : ∀ i∈V, 0<vol t (Y i))
    (sat : FlagSparse t V Y p) (hp : 0<p) : Capacity t V (axes R t) Y p := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨J,L',Q,C,F,bad⟩ := bad_sequence ha hc nd hn
  let Z := fun i => (Y i).map beginArc
  have ready : ∀ i∈V, Prepared t (Y i) F [] (Z i) :=
    fun i hi => begin_ready (hv i hi) F
  obtain ⟨c,cp,N,low⟩ := capacity_tail bad sat hp (l:=[]) (r:=J) rfl
    ready (w:=fun _ => 1) (fun n i hi => ((bad.pivot n).positive i hi).2)
  obtain ⟨M,high⟩ := bad.small c cp
  let n := N+M
  have lo := low n (by unfold n; omega)
  have hi := high n (by unfold n; omega)
  have he : familyProduct t V L' n Z =
      fp V (fun i => vol t ((Y i).map (L' n))) := by
    unfold familyProduct
    apply fp_congr
    intro i _
    rw [imageVol, show Z i=(Y i).map beginArc from rfl, List.map_map,List.map_map]
    rfl
  have one : ∀ k : Nat, (1:R)^k=1 := by
    intro k; induction k with
    | zero => grind
    | succ k ih => rw [Semiring.pow_succ,ih]; grind
  unfold top base at hi
  rw [(bad.pivot n).product] at hi
  rw [one,he] at lo
  grind


/-- Simultaneous sub-isotropic placement from the finite flag condition.
The only scalar hypotheses are ordered-field completeness, positive
square roots and the elementary Archimedean condition. -/
theorem flag_normalize (ha : Accumulates R) (hc : Complete R)
    (root : CapRank101.PositiveRoots R) (nd : t.Nodup) (hv : ∀ i∈V, 0<vol t (Y i))
    (sat : FlagSparse t V Y p) (hp : 0<p) :
    ∃ L, Legal t V (axes R t) Y L ∧ Balanced t (V.flatMap (transformed t Y L)) V.length p :=
  normalize root (arch_size ha) (init_axes nd hv) (positive_capacity ha hc nd hv sat hp)

variable {K ω ι : Type} [Field K] {v : ω → Place K} {d : Divisors v}

/-- The remaining input is strictly linear algebra over the constants,
not a matrix placement or capacity statement. -/
def FlagCoordinates (d : Divisors v) (α R : Type) [Field R] [LE R] [LT R] :=
  ∀ (ι : Type) (P : K → Prop) (s : List K) (b₀ : Basis d P s) (A : α → ι → K)
    (V : List α) (W : List (ι → K)) (p : Nat), Linear d P → V.Nodup →
    0 < p → Saturated b₀ A V W p →
      ∃ γ : Type, ∃ c : Nat, ∃ t : List γ, ∃ Y : α → List (γ → R),
        t.Nodup ∧ Coordinates b₀ A V W c t (axes R t) Y ∧ FlagSparse t V Y p

theorem flag_capacity (ha : Accumulates R) (hc : Complete R) (coord : FlagCoordinates d α R) :
    PositiveCapacityModel d α R := by
  intro ι P s b₀ A V W p hP hn hp hs
  obtain ⟨γ,c,t,Y,nd,hY,sat⟩ := coord ι P s b₀ A V W p hP hn hp hs
  have hv : ∀ i∈V, 0<vol t (Y i) := by
    intro i hi
    simpa using hY.init.boxes i hi
  exact ⟨γ,c,t,axes R t,Y,hY,positive_capacity ha hc nd hv sat hp⟩

theorem flag_basis {z : K} (res : ConstantResidue d) (hz : 0<sizeH d z)
    (ha : Accumulates R) (hc : Complete R) (root : CapRank101.PositiveRoots R)
    (coord : FlagCoordinates d α R) (J : Nat) :
    BasisIX d α J (2*chargeRate J) (anchorCost (2*chargeRate J) (2*windowRate J*sizeH d z)) :=
  capacity_basis res hz root (arch_size ha) (flag_capacity ha hc coord) J

end
end CapProjectionIX101
#print axioms CapProjectionIX101.positive_capacity
#print axioms CapProjectionIX101.flag_normalize
#print axioms CapProjectionIX101.flag_basis
