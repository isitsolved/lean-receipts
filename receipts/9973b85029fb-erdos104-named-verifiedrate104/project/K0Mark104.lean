import K0Pitch104
/-! One ray stays in the unit region. This removes the need to
construct projective residue labels or prove coarse uniqueness first. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {w x y : Space K}

def TrivialInts (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n in U.toFilter, ¬ (v n).inside 0 k

theorem High.times (g : High U v m h a w) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (k : ℕ) : High U v m h a (k • w) := by
  induction k with
  | zero => rw [zero_smul]; exact high_zero
  | succ k ih =>
    rw [succ_nsmul]
    simpa only [zero_sub,sub_neg_eq_add] using ih.sub (high_zero.sub g pos) pos

theorem High.cancel_times (triv : TrivialInts U v)
    {k : ℕ} (p : 0 < k) (g : High U v m h a (k • w)) :
    High U v m h a w := by
  obtain ⟨s,l,b⟩ := g
  refine ⟨s,l,?_⟩
  filter_upwards [triv k p,b] with i n h
  by_contra x
  have q := K1.away_mul n x
  rw [zero_add] at q
  exact q (by simpa only [Pi.smul_apply,nsmul_eq_mul] using h)

/-- If the forward orbit ever enters the excluded coarse class,
then the reverse orbit never enters its excluded class. -/
theorem safe_ray (pos : ∀ᶠ n in U.toFilter, 0 < h n) (triv : TrivialInts U v)
    (start : ¬High U v m h a (w-x)) :
    (∀ k : ℕ, ¬High U v m h a (w+k • (y-x)-x)) ∨
    (∀ k : ℕ, ¬High U v m h a (w+k • (x-y)-y)) := by
  by_cases e : ∀ k : ℕ, ¬High U v m h a (w+k • (y-x)-x)
  · exact Or.inl e
  push Not at e
  obtain ⟨k,u⟩ := e
  right
  intro j z
  have r := u.sub z pos
  rw [show w+k • (y-x)-x-(w+j • (x-y)-y) = (k+j+1) • (y-x) by
    rw [add_smul,add_smul,one_smul,show x-y=-(y-x) by abel,smul_neg]; abel] at r
  have l := High.cancel_times triv (by omega) r
  apply start
  simpa only [add_sub_right_comm w (k • (y-x)) x,add_sub_cancel_right] using u.sub (l.times pos k) pos

theorem distinct_ray (pos : ∀ᶠ n in U.toFilter, 0 < h n) (triv : TrivialInts U v)
    (nonzero : ¬High U v m h a x) (w : Space K) :
    Function.Injective (fun k : ℕ => ball U v m h .strict a (w+k • x)) := by
  have neq : ∀ i j : ℕ, i < j →
      ball U v m h .strict a (w+i • x) ≠ ball U v m h .strict a (w+j • x) := by
    intro i j p e
    have k : High U v m h a (w+j • x-(w+i • x)) :=
      (ball_eq (d:=.strict) pos _ _).mp e.symm
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le p.le
    rw [hd,add_smul,← add_assoc,add_sub_cancel_left] at k
    exact nonzero (High.cancel_times triv (by omega) k)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (neq i j l e).elim
  · exact l
  exact (neq j i l e.symm).elim

variable [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {μ : ∀ n, Law (X n)} {P : ∀ n, X n → K n}

def credit (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (v : ∀ n, LocalOrder (K n))
    (m h : ℕ → ℝ) (a : ℝ) (P : ∀ n, X n → K n) (w : Space K) :=
  mass U μ (fiber (label U v m h .strict a P) (ball U v m h .strict a w))

theorem ray_cost (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (triv : TrivialInts U v)
    (atom : 0 < credit U μ v m h a P w)
    (step : ∀ k : ℕ, 0 < credit U μ v m h a P (w+k • x) →
      credit U μ v m h a P (w+k • x) ≤ credit U μ v m h a P (w+k • x+x)) :
    High U v m h a x := by
  have g (k : ℕ) : credit U μ v m h a P w ≤ credit U μ v m h a P (w+k • x) := by
    induction k with
    | zero => rw [zero_smul,add_zero]
    | succ j ih =>
      rw [succ_nsmul,← add_assoc]
      exact ih.trans (step j (atom.trans_le ih))
  by_contra n
  have b := large_finite (μ:=μ) (good_fiber free pos)
    (fiber_disjoint (label U v m h .strict a P)) (half_pos atom)
  apply Set.infinite_range_of_injective (distinct_ray pos triv n w)
  apply b.subset
  rintro _ ⟨k,rfl⟩
  exact (half_lt_self atom).trans_le (g k)

theorem ClosedCut.times (g : ClosedCut U v m h a w) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (k : ℕ) : ClosedCut U v m h a (k • w) := by
  induction k with
  | zero => rw [zero_smul]; exact high_zero.closed pos
  | succ k ih => rw [succ_nsmul]; exact ih.add g

theorem ClosedCut.ray (g : ClosedCut U v m h a (w-x)) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (δ : ClosedCut U v m h a (y-x)) (k : ℕ) :
    ClosedCut U v m h a (w+k • (y-x)-x) := by
  rw [add_sub_right_comm]
  exact g.add (δ.times pos k)

theorem no_unit_shift (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (triv : TrivialInts U v)
    (start : Exact U v m h a (w-x)) (shift : ClosedCut U v m h a (y-x))
    (atom : 0 < credit U μ v m h (a+t) P w)
    (fwd : ∀ z, Exact U v m h a (z-x) → 0 < credit U μ v m h (a+t) P z →
      credit U μ v m h (a+t) P z ≤ credit U μ v m h (a+t) P (z+(y-x)))
    (rev : ∀ z, Exact U v m h a (z-y) → 0 < credit U μ v m h (a+t) P z →
      credit U μ v m h (a+t) P z ≤ credit U μ v m h (a+t) P (z+(x-y))) :
    High U v m h (a+t) (y-x) := by
  rcases safe_ray pos triv start.2 (y:=y) with k|k
  · exact ray_cost free pos triv atom (fun i => fwd _ ⟨start.1.ray pos shift i,k i⟩)
  · have g := start.1.trans (shift.swap pos)
    exact (ray_cost free pos triv atom (x:=x-y)
      (fun i => rev _ ⟨g.ray pos (shift.swap pos) i,k i⟩)).swap pos

end
end Erdos104.Sandwich
/-! A pair of positive rectangles with the same first fine center.
Transport along a unit-region fine class uses single-coordinate tests
at the omitted role, in opposite directions on the two rectangles. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K T : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {x y z w c d u l p q : Space K}

theorem Incident.exact (f : Incident U x y c d) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (e : Exact U v (-m) h (-a) (y-d)) : Exact U v m h a (x-c) := by
  refine ⟨?_,f.exclusive pos e.1⟩
  simpa only [neg_neg] using f.swap.integral pos e.2

theorem Incident.origin (f : Incident U x y c d) :
    Incident U (x-c) (y-d) 0 0 :=
  f.mono fun i b => by simpa only [Pi.sub_apply,Pi.zero_apply,sub_zero] using b

theorem relative_transfer (f : Incident U x y c d) (g : Incident U z w u l)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (b : Exact U v (-m) h (-a) (y-d))
    (e : High U v m h (a+t) ((x-c)-(z-u))) :
    High U v (-m) h (-a+t) ((y-d)-(w-l)) :=
  f.origin.transfer g.origin pos nt e (by rw [sub_zero]; exact b.1)

theorem move_along (f : Incident U x y c d) (g : Incident U z w u l)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (b : Exact U v (-m) h (-a) (y-d))
    (e : High U v m h (a+t) (x-z)) (e' : High U v m h (a+t) (c-u)) :
    High U v (-m) h (-a+t) ((y-d)-(w-l)) := by
  apply relative_transfer f g pos nt b
  rw [show x-c-(z-u)=(x-z)-(c-u) by abel]
  exact e.sub e' pos

theorem unit_change {x' c' : Space K} (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (b : Exact U v m h a (x-c))
    (e : High U v m h (a+t) (x'-x)) (e' : High U v m h (a+t) (c'-c)) :
    Exact U v m h a (x'-c') := by
  apply b.move _ pos
  rw [show x'-c'-(x-c)=x'-x-(c'-c) by abel]
  exact (e.sub e' pos).lower (le_add_of_nonneg_right nt)

variable [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] {τ : ∀ n, Law (T n)}
    {P Q : ∀ n, T n → K n} {H B : Set (Space T)}

structure Site (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n))
    (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (a t : ℝ)
    (P Q : ∀ n, T n → K n) (c d : Space K) (H : Set (Space T)) : Prop where
  good : Good U τ H
  nonzero : 0 < mass U τ H
  left : ∀ u, Independent U τ (insideClass U v m h (a+t) u P) H
  right : ∀ w, Independent U τ (insideClass U v (-m) h (-a+t) w Q) H
  data : ∀ i ∈ H, ∃ c' d', High U v m h (a+t) (c'-c) ∧
    High U v (-m) h (-a+t) (d'-d) ∧ Incident U (lift P i) (lift Q i) c' d'

omit [∀ n, Nonempty (T n)] in
theorem independent_price {A D : Set (Space T)} (hp : 0 < mass U τ H)
    (e : Independent U τ A H) (b : Independent U τ D H)
    (m : ∀ i ∈ H, i ∈ A → i ∈ D) :
    mass U τ A ≤ mass U τ D := by
  apply le_of_mul_le_mul_right _ hp
  unfold Independent at e b
  rw [← e,← b]
  exact mono U τ (fun i k => ⟨m i k.2 k.1,k.2⟩)

theorem Site.shift (e : Site U τ v m h a t P Q c d H) (b : Site U τ v m h a t P Q u l B)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (same : High U v m h (a+t) (c-u)) (unit : Exact U v (-m) h (-a) (w-d))
    (atom : 0 < credit U τ v (-m) h (-a+t) Q w) :
    credit U τ v (-m) h (-a+t) Q w ≤ credit U τ v (-m) h (-a+t) Q (w+(l-d)) := by
  have k : 0 < mass U τ (insideClass U v (-m) h (-a+t) w Q ∩ H) := by
    rw [e.right]
    exact mul_pos atom e.nonzero
  obtain ⟨i,r,n⟩ := Good.witness k
  obtain ⟨c₀,d₀,hc,hd,f⟩ := e.data i n
  have y := (inside_class pos).mp r
  have ey := unit_change pos nt unit y hd
  have ex := f.exact pos ey
  apply le_trans (b:=credit U τ v m h (a+t) P (lift P i))
  · apply independent_price e.nonzero (e.right w) (e.left _)
    intro j v' p
    obtain ⟨c₁,d₁,kc,kd,g⟩ := e.data j v'
    have r₁ := y.trans (((inside_class pos).mp p).swap pos) pos
    have r₂ := hd.trans (kd.swap pos) pos
    have t₀ := move_along (m:=-m) (a:=-a) f.swap g.swap pos nt
      (by simpa only [neg_neg] using ex) r₁ r₂
    rw [neg_neg,neg_neg] at t₀
    apply (inside_class pos).mpr
    apply High.swap _ pos
    rw [show lift P i-lift P j=(lift P i-c₀-(lift P j-c₁))+(c₀-c₁) by abel]
    exact t₀.add (hc.trans (kc.swap pos) pos) pos
  · apply independent_price b.nonzero (b.left (lift P i)) (b.right _)
    intro j v' p
    obtain ⟨c₁,d₁,kc,kd,g⟩ := b.data j v'
    have r₁ := ((inside_class pos).mp p).swap pos
    have r₂ := (hc.trans same pos).trans (kc.swap pos) pos
    have t₀ := move_along f g pos nt ey r₁ r₂
    apply (inside_class pos).mpr
    rw [show lift Q j-(w+(l-d))=(lift Q i-w)-(lift Q i-d₀-(lift Q j-d₁))-(d₀-d)+(d₁-l)
      by abel]
    exact ((y.sub t₀ pos).sub hd pos).add kd pos

theorem Site.unique (e : Site U τ v m h a t P Q c d H) (b : Site U τ v m h a t P Q u l B)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (triv : TrivialInts U v)
    (same : High U v m h (a+t) (c-u))
    (unit : Exact U v (-m) h (-a) (w-d)) (close : ClosedCut U v (-m) h (-a) (l-d))
    (atom : 0 < credit U τ v (-m) h (-a+t) Q w) :
    High U v (-m) h (-a+t) (l-d) :=
  no_unit_shift free pos triv unit close atom
    (fun _ => e.shift b pos nt same) (fun _ => b.shift e pos nt (same.swap pos))

end
end Erdos104.Sandwich
/-! Separate nonlinear one-role labels, refined at depth 2t.
The larger rectangle has positive actual pair mass; full tests are
used there, and never conditioned on the diameter event. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X Y : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {x y z w p q r s : Space K}

theorem split_error (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (e : High U v m h (a+t) (p-x)) (f : High U v (-m) h (-a+t) (q-y))
    (g : High U v m h (a+t) (r-z)) (j : High U v (-m) h (-a+t) (s-w)) :
    High U v 0 h (2*t) (((p-r)*(q-s)-4)-
      (((p-z)*(q-w)-4)-((x-z)*(y-w)-(x-r)*(y-s)))) := by
  have b := e.scale (j.closed pos)
  have d := g.scale (f.closed pos)
  rw [add_neg_cancel,show a+t+(-a+t) = 2*t by ring] at b d
  rw [show ((p-r)*(q-s)-4)-(((p-z)*(q-w)-4)-((x-z)*(y-w)-(x-r)*(y-s))) =
    0-(p-x)*(s-w)-(r-z)*(q-y) by ring]
  exact (high_zero.sub b pos).sub d pos

variable [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {P Q : ∀ n, X n → K n} {R S : ∀ n, Y n → K n}
    {H : Set (Space (ProdSeq X Y))} {C : ℝ}

def matchX (P Q : ∀ n, X n → K n) (z w : Space K) : ∀ n, X n → K n :=
  fun n i => (P n i-z n)*(Q n i-w n)-4

def matchY (R S : ∀ n, Y n → K n) (x y z w : Space K) : ∀ n, Y n → K n :=
  fun n j => (x n-z n)*(y n-w n)-(x n-R n j)*(y n-S n j)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem patch_match (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {i : Space X} {j : Space Y} (l : i ∈ patch U v m h a t x y P Q)
    (k : j ∈ patch U v m h a t z w R S) :
    label U v 0 h .strict (2*t) (matchX P Q z w) i =
      label U v 0 h .strict (2*t) (matchY R S x y z w) j ↔
    High U v 0 h (2*t) ((lift P i-lift R j)*(lift Q i-lift S j)-4) := by
  unfold label
  rw [ball_eq pos]
  have b := split_error pos ((inside_class pos).mp l.1) ((inside_class pos).mp l.2)
    ((inside_class pos).mp k.1) ((inside_class pos).mp k.2)
  let d := (lift P i-lift R j)*(lift Q i-lift S j)-4
  let u := lift (matchX P Q z w) i-lift (matchY R S x y z w) j
  change High U v 0 h (2*t) (d-u) at b
  change High U v 0 h (2*t) u ↔ High U v 0 h (2*t) d
  exact ⟨fun e => by simpa only [sub_add_cancel] using b.add e pos,
    fun e => by simpa only [sub_sub_cancel] using e.sub b pos⟩

theorem refined_box (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (lt : t < 1) (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (good : Good U σ H) (hp : 0 < mass U σ H)
    (hit : H ⊆ event U (nearFour v h P Q R S))
    (loc : H ⊆ rect (patch U v m h a t x y P Q) (patch U v m h a t z w R S)) :
    ∃ A B, Good U μ A ∧ Good U ν B ∧ 0 < mass U σ (rect A B) ∧
      A ⊆ patch U v m h a t x y P Q ∧ B ⊆ patch U v m h a t z w R S ∧
      ∀ i ∈ A, ∀ j ∈ B, High U v 0 h (2*t) ((lift P i-lift R j)*(lift Q i-lift S j)-4) := by
  let f := label U v 0 h .strict (2*t) (matchX P Q z w)
  let g := label U v 0 h .strict (2*t) (matchY R S x y z w)
  have s : H ⊆ links f g := by
    intro i e
    apply (patch_match pos (loc e).1 (loc e).2).mpr
    refine ⟨2,by linarith only [lt],?_⟩
    simp only [Pi.zero_apply,zero_add]
    exact hit e
  obtain ⟨u,_,_,h⟩ := shared hc dom (good_fiber free pos) (good_fiber free pos) good s hp
  refine ⟨_ ∩ fiber f u,_ ∩ fiber g u,
    (patch_good free pos).inter (good_fiber free pos _),
    (patch_good free pos).inter (good_fiber free pos _),?_,
    Set.inter_subset_left,Set.inter_subset_left,?_⟩
  · exact h.trans_le (mono U σ (fun i j =>
      ⟨⟨(loc j.1).1,j.2.1⟩,⟨(loc j.1).2,j.2.2⟩⟩))
  · intro i k j l
    exact (patch_match pos k.1 l.1).mp (Eq.trans k.2 (Eq.symm l.2))

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem fiber_patch (i : Space X) :
    fiber (fine U v m h a t P Q) (fine U v m h a t P Q i) =
      patch U v m h a t (lift P i) (lift Q i) P Q :=
  fine_eq _

def Active (U : Ultrafilter ℕ) (σ : ∀ n, Law (ProdSeq X Y n))
    (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (t : ℝ)
    (P Q : ∀ n, X n → K n) (R S : ∀ n, Y n → K n) (k : WindowKey K)
    (i j : CellKey K) :=
  0 < mass U σ (Window U v m h P Q R S k ∩ PairBox U v m h k.1 t P Q R S i j)

variable {k : WindowKey K} {i j : CellKey K}

theorem Active.realize (g : Active U σ v m h t P Q R S k i j) :
    ∃ b ∈ Window U v m h P Q R S k,
      fine U v m h k.1 t P Q (lift (fst X Y) b) = i ∧
      fine U v m h k.1 t R S (lift (snd X Y) b) = j := by
  obtain ⟨b,e,r,s⟩ := Good.witness g
  exact ⟨b,e,r,s⟩

theorem Active.box (g : Active U σ v m h t P Q R S k i j)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (lt : t < 1) (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    {u : Space X} {l : Space Y}
    (f : fine U v m h k.1 t P Q u = i) (r : fine U v m h k.1 t R S l = j) :
    ∃ A B, Good U μ A ∧ Good U ν B ∧ 0 < mass U σ (rect A B) ∧
      A ⊆ patch U v m h k.1 t (lift P u) (lift Q u) P Q ∧
      B ⊆ patch U v m h k.1 t (lift R l) (lift S l) R S ∧
      ∀ x ∈ A, ∀ y ∈ B, High U v 0 h (2*t) ((lift P x-lift R y)*(lift Q x-lift S y)-4) := by
  subst i j
  unfold Active PairBox at g
  rw [fiber_patch,fiber_patch] at g
  exact refined_box free pos lt dom hc
    ((Window.good free pos dom hc _).inter (dom.good hc
      (good_rect (patch_good free pos) (patch_good free pos)))) g
    (fun _ x => x.1.1.1) Set.inter_subset_right

end
end Erdos104.Sandwich
/-! The two endpoints at a refined site span a genuine unit chord
in each coordinate relative to the center, and pin the center modulo
the same fine classes. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {x y z w c d p q r s u l : Space K}

structure Mark (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a t : ℝ) (x y z w c d : Space K) : Prop where
  fst : Exact U v m h a (x-z)
  snd : Exact U v (-m) h (-a) (y-w)
  near : High U v 0 h (2*t) ((x-z)*(y-w)-4)
  left : Incident U x y c d
  right : Incident U z w c d

theorem Mark.axes (g : Mark U v m h a t x y z w c d) :
    Mark U v (-m) h (-a) t y x w z d c := by
  refine ⟨g.snd,?_,?_,g.left.swap,g.right.swap⟩
  · rw [neg_neg,neg_neg]; exact g.fst
  · rw [mul_comm (y-w)]; exact g.near

theorem Mark.flip (g : Mark U v m h a t x y z w c d)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Mark U v m h a t z w x y c d := by
  refine ⟨⟨g.fst.1.swap pos,fun e => g.fst.2 (e.swap pos)⟩,
    ⟨g.snd.1.swap pos,fun e => g.snd.2 (e.swap pos)⟩,?_,g.right,g.left⟩
  rw [show (z-x)*(w-y)-4=(x-z)*(y-w)-4 by ring]
  exact g.near

theorem Mark.mid (g : Mark U v m h a t x y z w c d) :
    High U v m h (a+t) (x-c+(z-c)) :=
  g.left.midpoint g.right g.fst.1 g.snd.2 g.near

theorem Mark.off (g : Mark U v m h a t x y z w c d)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t) :
    ¬High U v m h a (x-c) :=
  g.left.midpoint_not g.right pos g.fst g.snd.2 (g.near.lower (by linarith only [nt]))

theorem Mark.unit (g : Mark U v m h a t x y z w c d)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t) :
    Exact U v (-m) h (-a) (y-d) :=
  ⟨g.left.integral pos (g.off pos nt),g.axes.off pos nt⟩

theorem Mark.pin (g : Mark U v m h a t x y z w c d) (e : Mark U v m h a t p q r s u l)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (triv : TrivialInts U v)
    (f : High U v m h (a+t) (x-p)) (j : High U v m h (a+t) (z-r)) :
    High U v m h (a+t) (c-u) := by
  apply High.cancel_times (k:=2) triv (by decide)
  rw [show (2:ℕ) • (c-u)=(x-p+(z-r))-((x-c+(z-c))-(p-u+(r-u))) by rw [two_smul]; abel]
  exact (f.add j pos).sub (g.mid.sub e.mid pos) pos

theorem Mark.follow (g : Mark U v m h a t x y z w c d) (e : Mark U v m h a t p q r s u l)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (fc : High U v m h (a+t) (c-u)) (sc : High U v (-m) h (-a+t) (d-l))
    (f : High U v m h (a+t) (x-p)) :
    High U v (-m) h (-a+t) (y-q) := by
  have k := move_along g.left e.left pos nt (g.unit pos nt) f fc
  rw [show y-q=(y-d-(q-l))+(d-l) by abel]
  exact k.add sc pos

variable {T : ℕ → Type} [∀ n, Fintype (T n)] {τ : ∀ n, Law (T n)}
    {P Q : ∀ n, T n → K n} {H B : Set (Space T)}

theorem Site.axes (g : Site U τ v m h a t P Q c d H) :
    Site U τ v (-m) h (-a) t Q P d c H := by
  refine ⟨g.good,g.nonzero,g.right,?_,?_⟩
  · rw [neg_neg,neg_neg]; exact g.left
  intro i k
  obtain ⟨c',d',f,j,z⟩ := g.data i k
  rw [neg_neg,neg_neg]
  exact ⟨d',c',j,f,z.swap⟩

variable [∀ n, Nonempty (T n)]

theorem Mark.project (g : Mark U v m h a t x y z w c d) (e : Mark U v m h a t p q r s u l)
    (g₁ : Site U τ v m h a t P Q c d H) (e₁ : Site U τ v m h a t P Q u l B)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (triv : TrivialInts U v)
    (atom : 0 < credit U τ v (-m) h (-a+t) Q y)
    (close : ClosedCut U v (-m) h (-a) (y-q))
    (f : High U v m h (a+t) (x-p)) (j : High U v m h (a+t) (z-r)) :
    High U v (-m) h (-a+t) (y-q) ∧ High U v (-m) h (-a+t) (w-s) := by
  have fc := g.pin e pos triv f j
  have k := ((e.unit pos nt).1.swap pos).trans ((close.swap pos).trans (g.unit pos nt).1)
  have sc := (g₁.unique e₁ free pos nt triv fc (g.unit pos nt) k atom).swap pos
  exact ⟨g.follow e pos nt fc sc f,(g.flip pos).follow (e.flip pos) pos nt fc sc j⟩

theorem Mark.reverse (g : Mark U v m h a t x y z w c d) (e : Mark U v m h a t p q r s u l)
    (g₁ : Site U τ v m h a t P Q c d H) (e₁ : Site U τ v m h a t P Q u l B)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (triv : TrivialInts U v)
    (atom : 0 < credit U τ v m h (a+t) P x)
    (close : ClosedCut U v m h a (x-p))
    (f : High U v (-m) h (-a+t) (y-q)) (j : High U v (-m) h (-a+t) (w-s)) :
    High U v m h (a+t) (x-p) ∧ High U v m h (a+t) (z-r) := by
  have b := g.axes.project e.axes g₁.axes e₁.axes free pos nt triv
  rw [neg_neg,neg_neg] at b
  exact b atom close f j

end
end Erdos104.Sandwich
