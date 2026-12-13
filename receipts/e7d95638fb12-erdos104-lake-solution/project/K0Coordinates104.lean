import K0Match104
import K1Limit104

/-! Rational-to-real test passage on both sides of every threshold.
A possible zero rational is removed by a common sequence shift. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section

inductive Side
  | strict
  | closed

def cut {Z : Type} (d : Side) (a : ℝ) (A : ℝ → Set Z) : Set Z :=
  match d with
  | .strict => {x | ∃ s : ℝ, a < s ∧ x ∈ A s}
  | .closed => {x | ∀ s : ℝ, s < a → x ∈ A s}

def Along (d : Side) (a : ℝ) (u : ℕ → ℚ) :=
  (∀ n, u n ≠ 0) ∧ Tendsto (fun n => (u n:ℝ)) atTop (𝓝 a) ∧
    match d with
    | .strict => StrictAnti u ∧ ∀ n, a < u n
    | .closed => StrictMono u ∧ ∀ n, (u n:ℝ) < a

private theorem avoid_zero {v : ℕ → ℚ} (i : Function.Injective v) :
    ∃ k : ℕ, ∀ n, v (n+k) ≠ 0 := by
  by_cases z : ∃ m, v m = 0
  · obtain ⟨m,h⟩ := z
    exact ⟨m+1,fun n u => by have := i (u.trans h.symm); omega⟩
  · exact ⟨0,fun n u => z ⟨_,u⟩⟩

theorem approach (d : Side) (a : ℝ) : ∃ u, Along d a u := by
  cases d with
  | strict =>
    obtain ⟨v,mono,b,t⟩ := Real.exists_seq_rat_strictAnti_tendsto a
    obtain ⟨k,l⟩ := avoid_zero mono.injective
    exact ⟨fun n => v (n+k),l,t.comp (tendsto_add_atTop_nat k),
      (show StrictAnti (fun n => v (n+k)) from fun _ _ h => mono (by omega)),fun _ => b _⟩
  | closed =>
    obtain ⟨v,mono,b,t⟩ := Real.exists_seq_rat_strictMono_tendsto a
    obtain ⟨k,l⟩ := avoid_zero mono.injective
    exact ⟨fun n => v (n+k),l,t.comp (tendsto_add_atTop_nat k),
      (show StrictMono (fun n => v (n+k)) from fun _ _ h => mono (by omega)),fun _ => b _⟩

variable {a : ℝ} {u : ℕ → ℚ} {d : Side} {Z : Type} {A : ℝ → Set Z}

theorem Along.strict_eq (t : Along .strict a u) (g : Antitone A) (F : Set Z) :
    cut .strict a A ∩ F = ⋃ n, (A (u n) ∩ F) := by
  ext x
  constructor
  · rintro ⟨⟨s,n,h⟩,e⟩
    obtain ⟨j,k⟩ := (t.2.1.eventually_lt_const n).exists
    exact Set.mem_iUnion.mpr ⟨j,g k.le h,e⟩
  · intro h
    obtain ⟨j,n,e⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨_,t.2.2.2 j,n⟩,e⟩

theorem Along.closed_eq (t : Along .closed a u) (g : Antitone A) (F : Set Z) :
    cut .closed a A ∩ F = ⋂ n, (A (u n) ∩ F) := by
  ext x
  constructor
  · rintro ⟨h,e⟩
    exact Set.mem_iInter.mpr fun i => ⟨h _ (t.2.2.2 i),e⟩
  · intro h
    have p := Set.mem_iInter.mp h
    refine ⟨?_,(p 0).2⟩
    intro s l
    obtain ⟨j,k⟩ := (t.2.1.eventually_const_lt l).exists
    exact g k.le (p j).1

variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
  {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {U : Ultrafilter ℕ}

structure Ready (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n))
    (A : ℝ → Set (Space X)) : Prop where
  anti : Antitone A
  rational : ∀ r : ℚ, r ≠ 0 → Good U μ (A r)

variable {A : ℝ → Set (Space X)} {F : Set (Space X)}

theorem Ready.along (g : Ready U μ A) (free : U.toFilter ≤ atTop)
    (f : Good U μ F) (t : Along d a u) :
    Good U μ (cut d a A ∩ F) ∧
    Tendsto (fun n => mass U μ (A (u n) ∩ F)) atTop (𝓝 (mass U μ (cut d a A ∩ F))) := by
  have x (n) := (g.rational _ (t.1 n)).inter f
  cases d with
  | strict =>
    rw [t.strict_eq g.anti F]
    refine ⟨good_iUnion free x,increasing free x ?_⟩
    exact fun _ _ h => Set.inter_subset_inter
      (g.anti (Rat.cast_le.mpr (t.2.2.1.antitone h))) Set.Subset.rfl
  | closed =>
    rw [t.closed_eq g.anti F]
    refine ⟨good_iInter free x,decreasing free x ?_⟩
    exact fun _ _ h => Set.inter_subset_inter
      (g.anti (Rat.cast_le.mpr (t.2.2.1.monotone h))) Set.Subset.rfl

theorem Ready.approx (g : Ready U μ A) (free : U.toFilter ≤ atTop)
    (t : Along d a u) :
    Good U μ (cut d a A) ∧
    Tendsto (fun n => mass U μ (A (u n))) atTop (𝓝 (mass U μ (cut d a A))) := by
  simpa only [Set.inter_univ] using g.along free (good_all U μ) t

theorem Ready.good (g : Ready U μ A) (free : U.toFilter ≤ atTop) (d : Side) (a : ℝ) :
    Good U μ (cut d a A) := by
  obtain ⟨_,t⟩ := approach d a
  exact (g.approx free t).1

theorem Ready.align (g : Ready U μ A) (free : U.toFilter ≤ atTop)
    {B : ℝ → Set (Space Y)} (h : Ready U ν B)
    (e : ∀ r : ℚ, r ≠ 0 → mass U μ (A r) = mass U ν (B r)) (d : Side) (a : ℝ) :
    mass U μ (cut d a A) = mass U ν (cut d a B) := by
  obtain ⟨_,t⟩ := approach d a
  exact tendsto_nhds_unique_of_eventuallyEq (g.approx free t).2 (h.approx free t).2
    (Eventually.of_forall fun n => e _ (t.1 n))

def Independent (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (E F : Set (Space X)) :=
  mass U μ (E ∩ F) = mass U μ E * mass U μ F

omit [∀ n, Nonempty (X n)] in
theorem Independent.symm {E : Set (Space X)} (h : Independent U μ E F) :
    Independent U μ F E := by
  unfold Independent
  rw [Set.inter_comm,mul_comm]
  exact h

theorem Ready.test (g : Ready U μ A) (free : U.toFilter ≤ atTop)
    (f : Good U μ F) (e : ∀ r : ℚ, r ≠ 0 → Independent U μ (A r) F) (d : Side) (a : ℝ) :
    Independent U μ (cut d a A) F := by
  obtain ⟨_,t⟩ := approach d a
  exact tendsto_nhds_unique_of_eventuallyEq (g.along free f t).2
    ((g.approx free t).2.mul tendsto_const_nhds) (Eventually.of_forall fun n => e _ (t.1 n))

theorem Ready.product (g : Ready U μ A) (free : U.toFilter ≤ atTop)
    {B : ℝ → Set (Space X)} (h : Ready U μ B)
    (e : ∀ r s : ℚ, r ≠ 0 → s ≠ 0 → Independent U μ (A r) (B s))
    (d d' : Side) (a b : ℝ) : Independent U μ (cut d a A) (cut d' b B) := by
  apply g.test free (h.good free d' b) _ d a
  intro r nr
  exact (h.test free (g.rational r nr) (fun s ns => (e r s nr ns).symm) d' b).symm

variable {K : ℕ → Type} [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)}
  {m h : ℕ → ℝ} {z : ∀ n, X n → K n}

def profile (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (z : ∀ n, X n → K n) (s : ℝ) : Set (Space X) :=
  event U (fun n x => (v n).inside (m n+s*h n) (z n x))

omit [∀ n, Nonempty (X n)] in
theorem ready_profile (μ : ∀ n, Law (X n)) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Ready U μ (profile U v m h z) := by
  refine ⟨?_,fun _ _ => good_internal U μ _⟩
  intro a b l
  apply event_mono
  exact pos.mono fun n p _ => inside_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right l p.le))

omit [∀ n, Nonempty (X n)] [∀ n, Fintype (X n)] in
theorem open_profile (x : Space X) :
    x ∈ cut .strict a (profile U v m h z) ↔ High U v m h a (fun n => z n (x n)) := Iff.rfl

omit [∀ n, Nonempty (X n)] [∀ n, Fintype (X n)] in
theorem closed_profile (x : Space X) :
    x ∈ cut .closed a (profile U v m h z) ↔ ClosedCut U v m h a (fun n => z n (x n)) := Iff.rfl

theorem good_high (μ : ∀ n, Law (X n)) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (v : ∀ n, LocalOrder (K n)) (m : ℕ → ℝ) (z : ∀ n, X n → K n)
    (free : U.toFilter ≤ atTop) (a : ℝ) :
    Good U μ {x | High U v m h a (fun n => z n (x n))} :=
  (ready_profile (v:=v) (m:=m) (z:=z) μ pos).good free .strict a

theorem good_exact (μ : ∀ n, Law (X n)) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (v : ∀ n, LocalOrder (K n)) (m : ℕ → ℝ) (z : ∀ n, X n → K n)
    (free : U.toFilter ≤ atTop) (a : ℝ) :
    Good U μ {x | Exact U v m h a (fun n => z n (x n))} := by
  have g := ready_profile (v:=v) (m:=m) (z:=z) μ pos
  exact (g.good free .closed a).diff (g.good free .strict a)

end
end Erdos104.Sandwich
/-! From finite test errors to the independent-event identities used
at the limit. The other two roles stay separate; arbitrary conditions
on the pair of roles are not used. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {X Y Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
  [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
  {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {π : ∀ n, Law (Z n)} {U : Ultrafilter ℕ}

def vanishing (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (A B : Code X) :=
  Tendsto (fun n => (μ n).mass (fun x => A n x ∧ B n x) - (μ n).mass (A n)*(μ n).mass (B n))
    U.toFilter (𝓝 0)

theorem internal_test {A B : Code X} (h : vanishing U μ A B) :
    Independent U μ (event U A) (event U B) := by
  have t := (converges U μ (fun n x => A n x ∧ B n x)).sub
    ((converges U μ A).mul (converges U μ B))
  unfold Independent
  rw [← event_and,internal,internal,internal]
  exact sub_eq_zero.mp (tendsto_nhds_unique t h)

theorem internal_align {A : Code X} {B : Code Y}
    (h : Tendsto (fun n => (μ n).mass (A n) - (ν n).mass (B n)) U.toFilter (𝓝 0)) :
    mass U μ (event U A) = mass U ν (event U B) := by
  rw [internal,internal]
  exact sub_eq_zero.mp (tendsto_nhds_unique ((converges U μ A).sub (converges U ν B)) h)

variable {E F R G : Set (Space X)}

theorem intersect_loss (e : Good U μ E) (f : Good U μ F) (r : Good U μ R) (g : Good U μ G)
    (u : F ⊆ E) (v : G ⊆ R) :
    mass U μ (E ∩ R) - mass U μ (F ∩ G) ≤
      (mass U μ E - mass U μ F) + (mass U μ R - mass U μ G) := by
  rw [← (e.inter r).subtract (f.inter g) (Set.inter_subset_inter u v),
    ← e.subtract f u,← r.subtract g v]
  apply le_trans _ ((e.diff f).subadd (r.diff g))
  apply mono
  rintro x ⟨⟨a,b⟩,n⟩
  by_cases m : x ∈ F
  · exact Or.inr ⟨b,fun k => n ⟨m,k⟩⟩
  · exact Or.inl ⟨a,m⟩

theorem test_from_below (e : Good U μ E) (r : Good U μ R)
    (approx : ∀ η : ℝ, 0 < η → ∃ G, Good U μ G ∧ G ⊆ R ∧
      mass U μ R - mass U μ G ≤ η ∧ Independent U μ E G) : Independent U μ E R := by
  unfold Independent
  have h (η : ℝ) (pos : 0 < η) :
      mass U μ (E ∩ R) ≤ mass U μ E * mass U μ R + η ∧
      mass U μ E * mass U μ R ≤ mass U μ (E ∩ R) + η := by
    obtain ⟨G,g,s,b,w⟩ := approx η pos
    have x := intersect_loss e e r g Set.Subset.rfl s
    have y := mono U μ (Set.inter_subset_inter (Set.Subset.rfl (s:=E)) s)
    have z := mul_le_mul_of_nonneg_left (mono U μ s) (nn U μ E)
    have t := mul_le_of_le_one_left (sub_nonneg.mpr (mono U μ s)) (cap U μ E)
    unfold Independent at w
    constructor <;> linarith only [b,w,x,y,z,t]
  exact le_antisymm (le_of_forall_pos_le_add fun _ p => (h _ p).1)
    (le_of_forall_pos_le_add fun _ p => (h _ p).2)

variable {f : ∀ n, X n → Y n} {g : ∀ n, X n → Z n}
    {B : Set (Space Y)} {D : Set (Space Z)}

theorem rectangle_test {A : Code X} (p : Preserves U μ ν f) (q : Preserves U μ π g)
    (b : Good U ν B) (d : Good U π D)
    (test : ∀ (L : Code Y) (M : Code Z), vanishing U μ A
      (fun n x => L n (f n x) ∧ M n (g n x))) :
    Independent U μ (event U A) ((lift f ⁻¹' B) ∩ (lift g ⁻¹' D)) := by
  apply test_from_below (good_internal U μ _) ((p.good b).inter (q.good d))
  intro η pos
  obtain ⟨L,a,u⟩ := lower U ν B (half_pos pos)
  obtain ⟨M,c,v⟩ := lower U π D (half_pos pos)
  have x := p.good (good_internal U ν L)
  have y := q.good (good_internal U π M)
  have z := Set.preimage_mono (f:=lift f) a
  have w := Set.preimage_mono (f:=lift g) c
  refine ⟨_,x.inter y,Set.inter_subset_inter z w,?_,?_⟩
  · apply (intersect_loss (p.good b) x (q.good d) y z w).trans
    rw [p.mass_eq b,p.mass_eq (good_internal U ν L),q.mass_eq d,q.mass_eq (good_internal U π M),
      internal,internal]
    linarith only [u,v]
  · rw [preimage,preimage,← event_and]
    exact internal_test (test L M)

variable {K : ℕ → Type} [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)}
    {m h : ℕ → ℝ} {z : ∀ n, X n → K n}

def atSlope (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (z : ∀ n, X n → K n) (r : ℚ) : Code X :=
  fun n x => (v n).inside (m n+r*h n) (z n x)

theorem cut_rectangle (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (p : Preserves U μ ν f) (q : Preserves U μ π g)
    (b : Good U ν B) (d : Good U π D)
    (test : ∀ (r : ℚ), r ≠ 0 → ∀ (L : Code Y) (M : Code Z),
      vanishing U μ (atSlope v m h z r) (fun n x => L n (f n x) ∧ M n (g n x)))
    (s : Side) (a : ℝ) :
    Independent U μ (cut s a (profile U v m h z)) ((lift f ⁻¹' B) ∩ (lift g ⁻¹' D)) := by
  apply (ready_profile μ pos).test free ((p.good b).inter (q.good d)) _ s a
  intro r nr
  exact rectangle_test p q b d (test _ nr)

theorem cut_align {w : ∀ n, Y n → K n}
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (test : ∀ r : ℚ, r ≠ 0 →
      Tendsto (fun n => (μ n).mass (atSlope v m h z r n) - (ν n).mass (atSlope v m h w r n))
        U.toFilter (𝓝 0)) (s : Side) (a : ℝ) :
    mass U μ (cut s a (profile U v m h z)) = mass U ν (cut s a (profile U v m h w)) := by
  apply (ready_profile μ pos).align free (ready_profile ν pos) _ s a
  intro r nr
  exact internal_align (test _ nr)

theorem cut_product {m' : ℕ → ℝ} {w : ∀ n, X n → K n}
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (test : ∀ r t : ℚ, r ≠ 0 → t ≠ 0 →
      vanishing U μ (atSlope v m h z r) (atSlope v m' h w t))
    (s s' : Side) (a b : ℝ) :
    Independent U μ (cut s a (profile U v m h z)) (cut s' b (profile U v m' h w)) := by
  apply (ready_profile μ pos).product free (ready_profile μ pos) _ s s' a b
  intro r t nr nt
  exact internal_test (test r t nr nt)

end
end Erdos104.Sandwich
/-! Independence of the two coordinate matching predicates under
the independent endpoint law, not under the actual record law. -/

namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet Finset
open scoped Classical
noncomputable section
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] {U : Ultrafilter ℕ}
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {I J : Type}

theorem Independent.pieces {E : Set (Space X)} {G : I → Set (Space X)}
    (eg : Good U μ E) (g : ∀ i, Good U μ (G i))
    (d : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (test : ∀ i, Independent U μ E (G i)) (T : Finset I) :
    Independent U μ E (pieces G T) := by
  let B := fun i => E ∩ G i
  have h : E ∩ Sandwich.pieces G T = Sandwich.pieces B T := by
    ext x
    constructor
    · rintro ⟨j,i,m,v⟩
      exact ⟨i,m,j,v⟩
    · rintro ⟨i,m,j,v⟩
      exact ⟨j,i,m,v⟩
  have k := disjoint_sum (A:=B) (fun i => eg.inter (g i))
    (fun i j n => (d i j n).mono Set.inter_subset_right Set.inter_subset_right) T
  unfold Independent
  rw [h,k.2,(disjoint_sum g d T).2,mul_sum]
  exact sum_congr rfl fun i _ => test i

theorem Independent.rectangle {A B : Set (Space X)} {C D : Set (Space Y)}
    (a : Good U μ A) (b : Good U μ B) (c : Good U ν C) (d : Good U ν D)
    (h : Independent U μ A B) (k : Independent U ν C D) :
    Independent U (pairLaw μ ν) (rect A C) (rect B D) := by
  have e : rect A C ∩ rect B D = rect (A ∩ B) (C ∩ D) := by
    ext
    exact and_and_and_comm
  unfold Independent
  rw [e,mass_rect (a.inter b) (c.inter d),mass_rect a c,mass_rect b d,h,k]
  ring

structure Matched (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n))
    (f : Space X → I) (g : Space Y → I) : Prop where
  left : ∀ i, Good U μ (fiber f i)
  right : ∀ i, Good U ν (fiber g i)
  joint : Good U (pairLaw μ ν) (links f g)

variable {f : Space X → I} {g : Space Y → I} {p : Space X → J} {q : Space Y → J}

theorem Matched.test (m : Matched U μ ν f g) {E : Set (Space (ProdSeq X Y))}
    (e : Good U (pairLaw μ ν) E) (h : ∀ i, Independent U (pairLaw μ ν) E (boxes f g i)) :
    Independent U (pairLaw μ ν) E (links f g) := by
  apply test_from_below e m.joint
  intro η pos
  obtain ⟨T,_,b,r,_⟩ := finite_match m.left m.right m.joint pos
  have s := boxes_match f g T
  rw [m.joint.subtract b s] at r
  exact ⟨_,b,s,r,Independent.pieces e
    (fun i => good_rect (m.left i) (m.right i)) (boxes_disjoint f g) h T⟩

theorem Matched.product (m : Matched U μ ν f g) (n : Matched U μ ν p q)
    (a : ∀ i j, Independent U μ (fiber f i) (fiber p j))
    (b : ∀ i j, Independent U ν (fiber g i) (fiber q j)) :
    Independent U (pairLaw μ ν) (links f g) (links p q) := by
  apply n.test m.joint
  intro j
  apply Independent.symm
  apply m.test (good_rect (n.left j) (n.right j))
  intro i
  exact (Independent.rectangle (m.left i) (n.left j) (m.right i) (n.right j)
    (a i j) (b i j)).symm

end
end Erdos104.Sandwich
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section

variable {K X Y : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ} {d : Side} {a : ℝ}

def Near (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (d : Side) (a : ℝ) (z : Space K) : Prop :=
  match d with
  | .strict => High U v m h a z
  | .closed => ClosedCut U v m h a z

theorem Near.zero : Near U v m h d a (fun _ => 0) := by
  cases d with
  | strict => exact ⟨a+1,lt_add_one _,Eventually.of_forall fun _ => Or.inl rfl⟩
  | closed => exact fun _ _ => Eventually.of_forall fun _ => Or.inl rfl

theorem Near.sub (pos : ∀ᶠ n in U.toFilter, 0 < h n) {z w : Space K}
    (x : Near U v m h d a z) (y : Near U v m h d a w) :
    Near U v m h d a (fun n => z n - w n) := by
  cases d with
  | strict =>
    obtain ⟨s,l,z'⟩ := x
    obtain ⟨t,k,w'⟩ := y
    refine ⟨min s t,lt_min l k,?_⟩
    filter_upwards [pos,z',w'] with n hp p q
    exact inside_sub
      (inside_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_left s t) hp.le)) p)
      (inside_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right s t) hp.le)) q)
  | closed =>
    intro s l
    exact ((x s l).and (y s l)).mono fun _ t => inside_sub t.1 t.2

def ball (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (d : Side) (a : ℝ) (x : Space K) : Set (Space K) :=
  {z | Near U v m h d a (fun n => x n-z n)}

theorem ball_eq (pos : ∀ᶠ n in U.toFilter, 0 < h n) (x y : Space K) :
    ball U v m h d a x = ball U v m h d a y ↔
      Near U v m h d a (fun n => x n-y n) := by
  constructor
  · intro e
    change y ∈ ball U v m h d a x
    rw [e]
    change Near _ _ _ _ _ _ (fun n => y n-y n)
    simp only [sub_self]
    exact Near.zero
  · intro f
    ext z
    have rev : Near U v m h d a (fun n => y n - x n) := by
      have t := Near.sub pos Near.zero f
      simpa only [zero_sub,neg_sub] using t
    constructor
    · intro p
      have t := Near.sub pos (show Near U v m h d a (fun n => x n-z n) from p) f
      simp only [sub_sub_sub_cancel_left] at t
      exact t
    · intro p
      have t := Near.sub pos (show Near U v m h d a (fun n => y n-z n) from p) rev
      simp only [sub_sub_sub_cancel_left] at t
      exact t

def label (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (d : Side) (a : ℝ) (z : ∀ n, X n → K n) (x : Space X) : Set (Space K) :=
  ball U v m h d a (lift z x)

def centered (z : ∀ n, X n → K n) (b : Space K) : ∀ n, X n → K n :=
  fun n x => z n x - b n

def delta (z : ∀ n, X n → K n) (w : ∀ n, Y n → K n) : ∀ n, ProdSeq X Y n → K n :=
  fun n x => z n x.1 - w n x.2

theorem fiber_label (pos : ∀ᶠ n in U.toFilter, 0 < h n) (z : ∀ n, X n → K n)
    (b : Space K) : fiber (label U v m h d a z) (ball U v m h d a b) =
      cut d a (profile U v m h (centered z b)) := by
  ext x
  change ball U v m h d a (lift z x) = ball U v m h d a b ↔ _
  rw [ball_eq pos]
  cases d <;> rfl

theorem links_label (pos : ∀ᶠ n in U.toFilter, 0 < h n) (z : ∀ n, X n → K n)
    (w : ∀ n, Y n → K n) :
    links (label U v m h d a z) (label U v m h d a w) =
      cut d a (profile U v m h (delta z w)) := by
  ext x
  change ball U v m h d a (lift z (lift (fst X Y) x)) =
    ball U v m h d a (lift w (lift (snd X Y) x)) ↔ _
  rw [ball_eq pos]
  cases d <;> rfl

theorem label_cases (pos : ∀ᶠ n in U.toFilter, 0 < h n) (z : ∀ n, X n → K n)
    (i : Set (Space K)) :
    fiber (label U v m h d a z) i = ∅ ∨
      ∃ b, fiber (label U v m h d a z) i = cut d a (profile U v m h (centered z b)) := by
  rcases Set.eq_empty_or_nonempty (fiber (label U v m h d a z) i) with e | ⟨x,k⟩
  · exact Or.inl e
  · right
    refine ⟨lift z x,?_⟩
    change ball U v m h d a (lift z x) = i at k
    rw [← k,fiber_label pos]

variable [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {m' : ℕ → ℝ}
    {p q : ∀ n, X n → K n} {r s : ∀ n, Y n → K n} {d' : Side} {a' : ℝ}

theorem good_fiber (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (i : Set (Space K)) : Good U μ (fiber (label U v m h d a p) i) := by
  rcases label_cases (v:=v) (m:=m) (d:=d) (a:=a) pos p i with e|⟨b,e⟩
  · rw [e]; exact good_empty _ _
  · rw [e]; exact (ready_profile _ pos).good free _ _

theorem matched_labels (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Matched U μ ν (label U v m h d a p) (label U v m h d a r) := by
  refine ⟨good_fiber free pos,good_fiber free pos,?_⟩
  rw [links_label pos]
  exact (ready_profile _ pos).good free _ _

def TwoDisks (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (v : ∀ n, LocalOrder (K n))
    (m m' h : ℕ → ℝ) (p q : ∀ n, X n → K n) :=
  ∀ (i j : Space K) (r t : ℚ), r ≠ 0 → t ≠ 0 →
    vanishing U μ (atSlope v m h (centered p i) r) (atSlope v m' h (centered q j) t)

theorem TwoDisks.classes (test : TwoDisks U μ v m m' h p q)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (i j : Set (Space K)) :
    Independent U μ (fiber (label U v m h d a p) i) (fiber (label U v m' h d' a' q) j) := by
  rcases label_cases (v:=v) (m:=m) (d:=d) (a:=a) pos p i with e|⟨x,e⟩
  · simp [e,Independent,empty]
  rcases label_cases (v:=v) (m:=m') (d:=d') (a:=a') pos q j with f|⟨y,f⟩
  · simp [f,Independent,empty]
  rw [e,f]
  exact cut_product free pos (test _ _) _ _ _ _

/-- Under the independent pair law, the two coordinate differences
are independent at arbitrary real open or closed cuts, even at atoms. -/
theorem coordinate_match (left : TwoDisks U μ v m m' h p q)
    (right : TwoDisks U ν v m m' h r s)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (d d' : Side) (a a' : ℝ) :
    Independent U (pairLaw μ ν)
      (cut d a (profile U v m h (delta p r))) (cut d' a' (profile U v m' h (delta q s))) := by
  rw [← links_label pos,← links_label pos]
  exact (matched_labels free pos).product (matched_labels free pos)
    (left.classes free pos) (right.classes free pos)

end
end Erdos104.Sandwich
