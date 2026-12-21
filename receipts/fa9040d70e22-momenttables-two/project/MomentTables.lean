import Mathlib

/-!
# MomentTables

Source revision: https://github.com/kuprel/physics-lean/tree/adea852dae7b83f2e16bb6fd43adadd630dc578d/lean/math
The modules below follow dependency order, with imports collected above.
Each source block keeps its own scope. The closing checks name the results.
-/

/- math/MomentCombinations.lean -/
section
/-!
# Separating nonnegative linear combinations from the open box
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def combinations (K : ι → ι → ℝ) : Set (ι → ℝ) :=
  {v | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j, v j = ∑ i, w i * K i j}

theorem closed_under_mixtures (K : ι → ι → ℝ) : Convex ℝ (combinations K) := by
  rintro f ⟨u,p,r⟩ g ⟨v,q,s⟩ a b ha hb _
  refine ⟨fun i => a*u i+b*v i,fun i => add_nonneg (mul_nonneg ha (p i))
    (mul_nonneg hb (q i)),fun j => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,r j,s j,mul_sum,add_mul,
    sum_add_distrib,mul_assoc]

theorem row (K : ι → ι → ℝ) (i : ι) {t : ℝ} (p : 0 ≤ t) : t • K i ∈ combinations K := by
  refine ⟨fun k => if i = k then t else 0,fun k => by dsimp only; split <;> positivity,fun j => ?_⟩
  simp [ite_mul]

theorem coeffs (f : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have e : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f v = f (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := congrArg f e.symm
    _ = _ := by simp [mul_comm]

def box (ι : Type*) : Set (ι → ℝ) := Set.univ.pi (fun _ => Set.Ioo (1:ℝ) 2)

theorem separate_box [Nonempty ι] (K : ι → ι → ℝ) (d : Disjoint (box ι) (combinations K)) :
    ∃ y : ι → ℝ, 0 < ∑ j, y j ∧ (∀ i, ∑ j, y j*K i j ≤ 0) ∧
      ∀ z : ι → ℝ, (∀ j, 1 ≤ z j ∧ z j ≤ 2) → 0 ≤ ∑ j, y j*z j := by
  have m : Convex ℝ (box ι) := convex_pi fun _ _ => convex_Ioo _ _
  have h : IsOpen (box ι) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨f,c,u,v⟩ := geometric_hahn_banach_open m h (closed_under_mixtures K) d
  have a : c ≤ 0 := by
    have e := v 0 ⟨fun _ => 0, fun _ => le_rfl,fun _ => by simp⟩
    rwa [map_zero] at e
  have r (i : ι) : 0 ≤ f (K i) := by
    by_contra! o
    have k : 0 ≤ (c-1)/f (K i) :=
      div_nonneg_of_nonpos (by linarith only [a]) o.le
    have e := v _ (row K i k)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ o.ne] at e
    linarith only [e]
  let y := fun i => (-f) (Pi.single i 1)
  refine ⟨y,?_,fun i => ?_,fun z e => ?_⟩
  · have b : (fun _ : ι => (3:ℝ)/2) ∈ box ι := fun _ _ => by norm_num
    have g : 0 < (-f) (fun _ : ι => (3:ℝ)/2) := neg_pos.mpr ((u _ b).trans_le a)
    rw [coeffs,← sum_mul] at g
    exact pos_of_mul_pos_left g (by norm_num)
  · unfold y
    rw [← coeffs]
    exact neg_nonpos.mpr (r i)
  unfold y
  rw [← coeffs]
  have t : z ∈ closure (box ι) := by
    rw [box,closure_pi_set]
    intro j _
    rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    exact e j
  exact closure_minimal (t:= {z | 0 ≤ (-f) z}) (fun w hw =>
    (neg_nonneg.mpr ((u w hw).le.trans a)))
    (isClosed_le continuous_const (-f).continuous) t

end
end Theory.MomentApproximation
end

/- math/MomentCover.lean -/
section
/-!
# A finite family of intervals covering the line admits a subcover of multiplicity at most two
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def Covers (A : ι → Finset ι) (S : Finset ι) := ∀ j, ∃ i ∈ S, j ∈ A i

def exclusive (A : ι → Finset ι) (S : Finset ι) (i j : ι) :=
  j ∈ A i ∧ ∀ k ∈ S, j ∈ A k → k = i

def Intervals (A : ι → Finset ι) :=
  ∀ i, ∀ {j k l}, j ≤ k → k ≤ l → j ∈ A i → l ∈ A i → k ∈ A i

variable {A : ι → Finset ι} {S : Finset ι}

theorem prune (h : ∀ i, i ∈ A i) :
    ∃ S, Covers A S ∧ ∀ i ∈ S, ∃ j, exclusive A S i j := by
  let T := univ.filter (Covers A)
  have b : T.Nonempty := ⟨univ,mem_filter.mpr
    ⟨mem_univ _,fun i => ⟨i,mem_univ _,h i⟩⟩⟩
  obtain ⟨S,t,f⟩ := exists_min_image T card b
  have c := (mem_filter.mp t).2
  refine ⟨S,c,fun i hi => ?_⟩
  have n : ¬ Covers A (S.erase i) :=
    fun u => (card_erase_lt_of_mem hi).not_ge (f _ (mem_filter.mpr ⟨mem_univ _,u⟩))
  unfold Covers at n
  push Not at n
  obtain ⟨j,m⟩ := n
  have k (l : ι) (p : l ∈ S) (q : j ∈ A l) : l = i :=
    eq_of_mem_of_notMem_erase p fun e => m l e q
  obtain ⟨l,p,q⟩ := c j
  exact ⟨j,(k l p q) ▸ q,k⟩

omit [Fintype ι] in
theorem no_middle (h : Intervals A) {a b c x y z j : ι}
    (u : a ∈ S) (w : c ∈ S) (d : a ≠ b) (e : c ≠ b)
    (p : exclusive A S a x) (q : exclusive A S b y) (r : exclusive A S c z)
    (s : j ∈ A a) (t : j ∈ A c) (g : x ≤ y) (k : y ≤ z) : False := by
  rcases le_total j y with l|l
  · exact e (q.2 c w (h c l k t r.1))
  exact d (q.2 a u (h a g l p.1 s))

omit [Fintype ι] in
theorem overlap_le_two (h : Intervals A) (p : ∀ i ∈ S, ∃ j, exclusive A S i j) (j : ι) :
    (S.filter fun i => j ∈ A i).card ≤ 2 := by
  by_contra! n
  obtain ⟨a,u,b,v,c,w,d,e,f⟩ := two_lt_card.mp n
  obtain ⟨ha,ma⟩ := mem_filter.mp u
  obtain ⟨hb,mb⟩ := mem_filter.mp v
  obtain ⟨hc,mc⟩ := mem_filter.mp w
  obtain ⟨x,X⟩ := p a ha
  obtain ⟨y,Y⟩ := p b hb
  obtain ⟨z,Z⟩ := p c hc
  rcases le_total x y with i|i
  · rcases le_total y z with l|l
    · exact no_middle h ha hc d f.symm X Y Z ma mc i l
    rcases le_total x z with o|o
    · exact no_middle h ha hb e f X Z Y ma mb o l
    exact no_middle h hc hb e.symm d.symm Z X Y mc mb o i
  rcases le_total x z with l|l
  · exact no_middle h hb hc d.symm e.symm Y X Z mb mc i l
  rcases le_total y z with o|o
  · exact no_middle h hb ha f e Y Z X mb ma o l
  exact no_middle h hc ha f.symm d Z Y X mc ma o i

theorem cover (h : Intervals A) (u : ∀ i, i ∈ A i) :
    ∃ S : Finset ι, ∀ j, 1 ≤ (S.filter fun i => j ∈ A i).card ∧
      (S.filter fun i => j ∈ A i).card ≤ 2 := by
  obtain ⟨S,c,p⟩ := prune u
  refine ⟨S,fun j => ⟨?_,overlap_le_two h p j⟩⟩
  obtain ⟨i,d,f⟩ := c j
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨d,f⟩⟩

end
end Theory.MomentApproximation
end

/- math/MomentLayers.lean -/
section
/-!
# A strictly positive column with nonpositive weighted sum has a negative upper level set
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def above (f : ι → ℝ) (t : ℝ) := univ.filter (fun j => t ≤ f j)

variable {f y : ι → ℝ}

omit [Fintype ι] in
theorem layer_aux (S : Finset ι) (p : ∀ i ∈ S, 0 ≤ f i)
    (h : ∀ i ∈ S, 0 ≤ ∑ j ∈ S.filter (fun j => f i ≤ f j), y j) :
    0 ≤ ∑ j ∈ S, y j * f j := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|w
    · simp
    obtain ⟨k,m,u⟩ := exists_min_image S f w
    let R := S.filter (fun j => f k < f j)
    let g := fun j => f j - f k
    have r : R ⊂ S := ssubset_iff_of_subset (filter_subset _ _)
      |>.mpr ⟨k,m,fun hh => (lt_irrefl _ (mem_filter.mp hh).2)⟩
    have e : 0 ≤ ∑ j ∈ R, y j * g j := by
      apply ih R r (fun j hj => sub_nonneg.mpr (mem_filter.mp hj).2.le)
      intro i l
      have z : R.filter (fun j => g i ≤ g j) = S.filter (fun j => f i ≤ f j) := by
        ext j
        simp only [R,g,mem_filter,sub_le_sub_iff_right]
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,(mem_filter.mp l).2.trans_le a.2⟩,a.2⟩⟩
      rw [z]
      exact h i (mem_filter.mp l).1
    have a : 0 ≤ ∑ j ∈ S, y j := by
      simpa only [filter_true_of_mem u] using h k m
    have b : (∑ j ∈ R, y j*g j) = ∑ j ∈ S, y j*g j := by
      refine sum_subset r.1 fun j l o => ?_
      have t : f j = f k := le_antisymm
        (not_lt.mp fun k => o (mem_filter.mpr ⟨l,k⟩)) (u _ l)
      simp [g,t]
    rw [b] at e
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul] at e
    exact (mul_nonneg a (p k m)).trans (sub_nonneg.mp e)

theorem negative_level [Nonempty ι] (p : ∀ i, 0 < f i)
    (q : 0 < ∑ j, y j) (k : ∑ j, y j*f j ≤ 0) :
    ∃ i, (∑ j ∈ above f (f i), y j) < 0 := by
  by_contra! h
  obtain ⟨a,_,u⟩ := exists_min_image univ f univ_nonempty
  have r : 0 ≤ ∑ j, y j*(f j-f a) := by
    apply layer_aux univ (f:=fun j => f j-f a) (fun j m => sub_nonneg.mpr (u j m))
    intro i _
    simp only [sub_le_sub_iff_right]
    exact h i
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at r
  exact k.not_gt ((mul_pos q (p a)).trans_le (sub_nonneg.mp r))

end
end Theory.MomentApproximation
end

/- math/MomentDual.lean -/
section
/-!
# A signed functional on a family of positive unimodal functions

Each row gives a negative interval. Count a minimal cover to
produce a vector in the closed box with negative pairing.
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

structure Peaks (K : ι → ι → ℝ) : Prop where
  positive : ∀ i j, 0 < K i j
  peak : ∀ i j, K i j ≤ K i i
  between : ∀ i, ∀ {j k l t}, j ≤ k → k ≤ l → t ≤ K i j → t ≤ K i l → t ≤ K i k

theorem count_sum (A : ι → Finset ι) (S : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ A i, y j) =
      ∑ j, y j * ((S.filter fun i => j ∈ A i).card:ℝ) := by
  have e (i : ι) : (∑ j ∈ A i, y j) = ∑ j, if j ∈ A i then y j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem dual_box [Nonempty ι] {K : ι → ι → ℝ} (p : Peaks K) (y : ι → ℝ)
    (m : 0 < ∑ j, y j) (k : ∀ i, ∑ j, y j*K i j ≤ 0) :
    ∃ z : ι → ℝ, (∀ i, 1 ≤ z i ∧ z i ≤ 2) ∧ ∑ j, y j*z j < 0 := by
  choose a r using fun i => negative_level (p.positive i) m (k i)
  let A := fun i => above (K i) (K i (a i))
  have h : Intervals A := by
    intro i j k l x z e f
    exact mem_filter.mpr ⟨mem_univ _,p.between i x z (mem_filter.mp e).2 (mem_filter.mp f).2⟩
  have c (i) : i ∈ A i := mem_filter.mpr ⟨mem_univ _,p.peak i _⟩
  obtain ⟨S,f⟩ := cover h c
  refine ⟨fun j => ((S.filter fun i => j ∈ A i).card:ℝ),fun j => ?_,?_⟩
  · dsimp only
    exact_mod_cast f j
  have b : S.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact (card_pos.mp (f j).1).mono (filter_subset _ _)
  rw [← count_sum]
  exact sum_neg (fun i _ => r i) b

end
end Theory.MomentApproximation
end

/- math/MomentSlopes.lean -/
section
/-!
# Supporting slopes give a strictly positive unimodal family
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def OrderedSlopes (s u : ι → ℝ) :=
  ∀ i j k, i < j → j < k →
    (u j-u i)/(s j-s i) ≤ (u k-u j)/(s k-s j)

variable {s u : ι → ℝ}

theorem supporting (p : StrictMono s) (h : OrderedSlopes s u) (i : ι) :
    ∃ v : ℝ, ∀ j, u i + v*(s j-s i) ≤ u j := by
  let L := univ.filter (fun j => j < i)
  let R := univ.filter (fun j => i < j)
  have l : ∃ v : ℝ, (∀ j < i, (u i-u j)/(s i-s j) ≤ v) ∧
      (∀ j > i, v ≤ (u j-u i)/(s j-s i)) := by
    by_cases a : L.Nonempty
    · obtain ⟨k,t,w⟩ := exists_max_image L (fun j => (u i-u j)/(s i-s j)) a
      exact ⟨_,fun j hj => w j (mem_filter.mpr ⟨mem_univ _,hj⟩),
        fun j hj => h k i j (mem_filter.mp t).2 hj⟩
    have b (j) (hj : j < i) : False := a ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    by_cases c : R.Nonempty
    · obtain ⟨k,_,w⟩ := exists_min_image R (fun j => (u j-u i)/(s j-s i)) c
      exact ⟨_,fun j hj => (b j hj).elim,fun j hj => w j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
    exact ⟨0,fun j hj => (b j hj).elim,fun j hj => (c ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim⟩
  obtain ⟨v,a,b⟩ := l
  refine ⟨v,fun j => ?_⟩
  rcases lt_trichotomy j i with t|rfl|t
  · linarith only [(div_le_iff₀ (sub_pos.mpr (p t))).mp (a j t)]
  · simp
  linarith only [(le_div_iff₀ (sub_pos.mpr (p t))).mp (b j t)]

omit [Fintype ι] in
theorem chords (p : StrictMono s) (h : OrderedSlopes s u) {i j k : ι}
    (a : i ≤ j) (b : j ≤ k) (v w : ℝ) (l : u i ≤ v*s i+w) (r : u k ≤ v*s k+w) :
    u j ≤ v*s j+w := by
  rcases a.eq_or_lt with rfl|x
  · exact l
  rcases b.eq_or_lt with rfl|y
  · exact r
  have d := (div_le_div_iff₀ (sub_pos.mpr (p x)) (sub_pos.mpr (p y))).mp (h i j k x y)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (p (x.trans y)))
  linarith only [d,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr (p y).le),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (p x).le)]

def profile (s u v : ι → ℝ) (i j : ι) :=
  exp (u i + v i*(s j-s i) - u j)

theorem build_profile (p : StrictMono s) (h : OrderedSlopes s u) :
    ∃ v, Peaks (profile s u v) := by
  choose v m using supporting p h
  refine ⟨v,fun _ _ => exp_pos _,fun i j => ?_,?_⟩
  · rw [profile,profile,exp_le_exp]
    simpa only [sub_self,mul_zero,add_zero,sub_nonpos] using m i j
  intro i j k l t x z a b
  by_cases nt : 0 < t
  · rw [profile,← log_le_iff_le_exp nt] at a b ⊢
    have e := chords p h x z (v i) (u i-v i*s i-log t)
      (by linarith only [a]) (by linarith only [b])
    linarith only [e]
  exact (le_of_not_gt nt).trans (exp_pos _).le

end
end Theory.MomentApproximation
end

/- math/MomentApproximation.lean -/
section
/-!
# Every finite positive log-convex table is within a factor strictly below two of moments

The number of atoms needed is at most the size of the table.
The orders can be arbitrary distinct real numbers.
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem combine [Nonempty ι] {K : ι → ι → ℝ} (h : Peaks K) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
    ∀ j, 1 < ∑ i, w i*K i j ∧ ∑ i, w i*K i j < 2 := by
  have n : ¬Disjoint (box ι) (combinations K) := by
    intro d
    obtain ⟨y,m,q,u⟩ := separate_box K d
    obtain ⟨z,p,w⟩ := dual_box h y m q
    exact w.not_ge (u z p)
  obtain ⟨v,A,w,p,e⟩ := Set.not_disjoint_iff.mp n
  exact ⟨w,p,fun j => by rw [← e]; exact A j (Set.mem_univ _)⟩

theorem exponential_factor (a b u w : ℝ) (p : 0 < b) :
    w*exp (a + u - log b)*b = w*exp a*exp u := by
  rw [exp_sub,exp_add,exp_log p]
  field_simp

theorem two [Nonempty ι] {s M : ι → ℝ} (p : StrictMono s)
    (u : ∀ i, 0 < M i) (h : OrderedSlopes s (fun i => log (M i))) :
    ∃ a x : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
      ∀ j, M j < ∑ i, a i * (x i)^(s j) ∧ ∑ i, a i * (x i)^(s j) < 2*M j := by
  obtain ⟨v,e⟩ := build_profile p h
  obtain ⟨w,q,o⟩ := combine e
  let a := fun i => w i * exp (log (M i)-v i*s i)
  let x := fun i => exp (v i)
  refine ⟨a,x,fun i => mul_nonneg (q i) (exp_pos _).le,fun _ => exp_pos _,fun j => ?_⟩
  have f : (∑ i, w i * profile s (fun k => log (M k)) v i j) * M j =
      ∑ i, a i * (x i)^(s j) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold profile a x
    rw [← Real.exp_mul,show log (M i)+v i*(s j-s i) = log (M i)-v i*s i+v i*s j by ring,
      exponential_factor _ _ _ _ (u j)]
  rw [← f]
  exact ⟨lt_mul_of_one_lt_left (u j) (o j).1,mul_lt_mul_of_pos_right (o j).2 (u j)⟩

end
end Theory.MomentApproximation
end

/- math/SymmetricMomentsAdjacent.lean -/
section
/-!
# A consequence of all adjacent log-convexity tests for positive data
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {M : ℕ → ℝ} {m a b i j : ℕ}

def Adjacent (M : ℕ → ℝ) := ∀ n, M (n+1)^2 ≤ M n * M (n+2)

def pairedLog (M : ℕ → ℝ) (m i : ℕ) :=
  log (M (m-i)) + log (M (m+i)) - 2*log (M m)

def halfSpread (M : ℕ → ℝ) (m i : ℕ) :=
  √(M (m-i)*M (m+i))/M m

theorem increments (p : ∀ i, 0 < M i) (q : Adjacent M) :
    Monotone (fun i => log (M (i+1))-log (M i)) := by
  apply monotone_nat_of_le_succ
  intro i
  have t := Real.log_le_log (sq_pos_of_pos (p _)) (q i)
  rw [log_pow,log_mul (p _).ne' (p _).ne'] at t
  push_cast at t
  linarith only [t]

theorem pair_step (M : ℕ → ℝ) (h : i < m) :
    pairedLog M m (i+1) - pairedLog M m i =
      (log (M (m+i+1)) - log (M (m+i))) -
      (log (M (m-(i+1)+1)) - log (M (m-(i+1)))) := by
  rw [show m-(i+1)+1 = m-i by omega]
  unfold pairedLog
  rw [← add_assoc m i 1]
  ring

theorem pair_step_order (p : ∀ i, 0 < M i) (q : Adjacent M) (u : i ≤ j) (v : j < m) :
    pairedLog M m (i+1) - pairedLog M m i ≤ pairedLog M m (j+1) - pairedLog M m j := by
  rw [pair_step M (u.trans_lt v),pair_step M v]
  exact sub_le_sub (increments p q (show m+i ≤ m+j by omega))
    (increments p q (show m-(j+1) ≤ m-(i+1) by omega))

theorem pair_start (M : ℕ → ℝ) (m : ℕ) : pairedLog M m 0 = 0 := by
  simp only [pairedLog,Nat.sub_zero,add_zero]
  ring

theorem pair_nn (p : ∀ i, 0 < M i) (q : Adjacent M) (u : i ≤ m) :
    0 ≤ pairedLog M m i := by
  induction i with
  | zero => exact (pair_start M m).ge
  | succ i ih =>
    have k := increments p q (show m-(i+1) ≤ m+i by omega)
    have z := pair_step M (show i < m from u)
    exact (ih (by omega)).trans (sub_nonneg.mp ((sub_nonneg.mpr k).trans z.ge))

theorem pair_tangent (p : ∀ i, 0 < M i) (q : Adjacent M) (u : a < m) (v : b ≤ m) :
    pairedLog M m a + ((b:ℝ)-a) * (pairedLog M m (a+1)-pairedLog M m a) ≤ pairedLog M m b := by
  rcases le_total a b with h|h
  · induction b, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      push_cast
      linarith only [ih (by omega),pair_step_order p q hj v]
  have w (j : ℕ) (k : j ≤ a) :
      pairedLog M m a + ((j:ℝ)-a) * (pairedLog M m (a+1)-pairedLog M m a) ≤ pairedLog M m j := by
    induction k using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      push_cast at ih
      linarith only [ih,pair_step_order p q (show j ≤ a by omega) u]
  exact w b h

theorem pair_average (p : ∀ i, 0 < M i) (q : Adjacent M) (u : a < b) (v : b ≤ m) :
    (b:ℝ)*pairedLog M m a ≤ (a:ℝ)*pairedLog M m b := by
  have i := pair_tangent p q (u.trans_le v) (Nat.zero_le _)
  rw [pair_start,Nat.cast_zero] at i
  have j := pair_tangent p q (u.trans_le v) v
  have k : (a:ℝ) ≤ b := by exact_mod_cast u.le
  linarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) a)]

end
end Theory.SymmetricMoments
end

/- math/MomentPrefix.lean -/
section
/-!
# Moment approximation of a finite prefix and the universal relative ratio bound
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open SymmetricMoments
variable {M : ℕ → ℝ} {m i j k : ℕ}

theorem below_tangent {u : ℕ → ℝ} (h : Monotone (fun i => u (i+1)-u i)) (i j : ℕ) :
    u j + ((i:ℝ)-j)*(u (j+1)-u j) ≤ u i := by
  rcases le_total j i with t|t
  · induction i, t using Nat.le_induction with
    | base => simp
    | succ i t ih =>
      push_cast
      linarith only [ih,h t]
  induction t using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    push_cast at ih
    linarith only [ih,h hi.le]

theorem nat_slopes (p : ∀ i, 0 < M i) (q : Adjacent M) (m : ℕ) :
    OrderedSlopes (fun j : Fin (m+1) => (j.val:ℝ)) (fun j => log (M j)) := by
  intro i j k u v
  dsimp only
  have a := increments p q
  apply le_trans (b:=log (M (j.val+1))-log (M j))
  · rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (show i.val < j.val from u)))]
    linarith only [below_tangent (u:=fun i => log (M i)) a i j]
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show j.val < k.val from v)))]
  linarith only [below_tangent (u:=fun i => log (M i)) a k j]

theorem finite_prefix (p : ∀ i, 0 < M i) (q : Adjacent M) (m : ℕ) :
    ∃ a x : Fin (m+1) → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
      ∀ j ≤ m, M j < ∑ i, a i * (x i)^j ∧ ∑ i, a i * (x i)^j < 2*M j := by
  obtain ⟨a,x,u,v,h⟩ := two (show StrictMono (fun j : Fin (m+1) => (j.val:ℝ)) from
    fun _ _ e => Nat.cast_lt.mpr (Fin.lt_def.mp e))
    (fun i : Fin (m+1) => p i) (nat_slopes p q m)
  refine ⟨a,x,u,v,fun j k => ?_⟩
  simpa only [Real.rpow_natCast] using h ⟨j,Nat.lt_succ_of_le k⟩

theorem three_fifths {A B C D g : ℝ} (p : 0 < A) (q : 0 < B) (r : 0 < g)
    (a : A < C) (b : C < 2*A) (c : B < D) (d : D < 2*B) :
    (1-3/5)*(g*(A/B)) < (4/5*g)*(C/D) ∧
      (4/5*g)*(C/D) < (1+3/5)*(g*(A/B)) := by
  have t := q.trans c
  constructor
  · field_simp
    linarith only [mul_lt_mul_of_pos_right a q,mul_lt_mul_of_pos_left d p]
  field_simp
  linarith only [mul_lt_mul_of_pos_right b q,mul_lt_mul_of_pos_left c p]

end
end Theory.MomentApproximation
end

/- Result checks -/

#print axioms Theory.MomentApproximation.two
#print axioms Theory.MomentApproximation.combine
#print axioms Theory.MomentApproximation.finite_prefix
#print axioms Theory.MomentApproximation.three_fifths
