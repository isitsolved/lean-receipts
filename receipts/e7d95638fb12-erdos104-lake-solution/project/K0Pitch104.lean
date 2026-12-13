import K0Fine104
/-! A matched positive portion of a third-role rectangle has
a positive restriction to a fixed atom, with no requirement that
the portion itself be a pair-law event. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {T X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {U : Ultrafilter ℕ} {τ : ∀ n, Law (T n)}
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {I : Type} {f : Space X → I} {g : Space Y → I}
    {F : ∀ n, T n → X n} {G : ∀ n, T n → Y n}

def paired (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n) : ∀ n, T n → ProdSeq X Y n :=
  fun n r => (F n r,G n r)

def Coupled (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n)) (μ : ∀ n, Law (X n))
    (ν : ∀ n, Law (Y n)) (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n) :=
  ∀ B, Good U (pairLaw μ ν) B → mass U (pairLaw μ ν) B ≤ 0 →
    mass U τ (lift (paired F G) ⁻¹' B) ≤ 0

theorem coupled {C : ℝ} (hc : 0 < C)
    (dom : Dominates U σ (pairLaw μ ν) C) (pres : Preserves U τ σ (paired F G)) :
    Coupled U τ μ ν F G := by
  intro B g z
  rw [pres.mass_eq (dom.good hc g)]
  exact (dom.mass_le hc.le _).trans ((mul_le_mul_of_nonneg_left z hc.le).trans_eq (mul_zero _))

omit [∀ n, Nonempty (T n)] in
theorem Matched.light (a : Matched U μ ν f g)
    (free : U.toFilter ≤ atTop) (pair : Coupled U τ μ ν F G)
    {H : Set (Space T)} (match_on : ∀ x ∈ H, f (lift F x) = g (lift G x)) :
    mass U τ (H \ lift G ⁻¹' live U ν g) ≤ 0 := by
  let B := links f g \ lift (snd X Y) ⁻¹' live U ν g
  have b : Good U (pairLaw μ ν) B :=
    a.joint.diff ((second U μ ν).good (live_good free a.right))
  have t : mass U (pairLaw μ ν) B ≤ 0 := by
    apply row_bound
    intro x
    rcases (row B x).eq_empty_or_nonempty with e|⟨y,h⟩
    · rw [e,empty]
    have k : row B x ⊆ fiber g (g y) :=
      fun _ j => Eq.trans (Eq.symm j.1) h.1
    exact (mono U ν k).trans (le_of_not_gt h.2)
  have s : H \ lift G ⁻¹' live U ν g ⊆ lift (paired F G) ⁻¹' B :=
    fun x k => ⟨match_on x k.1,k.2⟩
  exact (mono U τ s).trans (pair _ b t)

theorem Matched.atom (a : Matched U μ ν f g)
    (free : U.toFilter ≤ atTop) (pair : Coupled U τ μ ν F G) (pr : Preserves U τ ν G)
    {H : Set (Space T)} (h : Good U τ H) (hp : 0 < mass U τ H)
    (match_on : ∀ x ∈ H, f (lift F x) = g (lift G x)) :
    ∃ i, 0 < mass U ν (fiber g i) ∧ 0 < mass U τ (H ∩ lift G ⁻¹' fiber g i) := by
  have b := pr.good (live_good free a.right)
  have t := (h.inter b).subadd (h.diff b)
  rw [Set.inter_union_sdiff] at t
  have k := a.light free pair match_on
  apply live_pull (t:=lift G) free a.right (fun _ => pr.good (a.right _)) h
  exact hp.trans_le (t.trans ((add_le_add le_rfl k).trans_eq (add_zero _)))

theorem three_cost {A B C H : Set (Space T)} (h : Good U τ H)
    (hp : 0 < mass U τ H) (a : Good U τ A) (b : Good U τ B) (c : Good U τ C)
    (x : Independent U τ A H) (y : Independent U τ B H) (z : Independent U τ C H)
    (ab : Disjoint A B) (ac : ∀ i ∈ H, i ∈ A → i ∉ C) (bc : ∀ i ∈ H, i ∈ B → i ∉ C) :
    mass U τ A + mass U τ B + mass U τ C ≤ 1 := by
  have u := (a.inter h).union (b.inter h)
  have d : Disjoint ((A ∩ H) ∪ (B ∩ H)) (C ∩ H) := by
    rw [Set.disjoint_left]
    rintro t (p|p) q
    · exact ac t p.2 p.1 q.1
    · exact bc t p.2 p.1 q.1
  have k : ((A ∩ H) ∪ (B ∩ H)) ∪ (C ∩ H) ⊆ H :=
    Set.union_subset (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      Set.inter_subset_right
  have j := mono U τ k
  rw [u.add (c.inter h) d,(a.inter h).add (b.inter h)
    (ab.mono Set.inter_subset_left Set.inter_subset_left),x,y,z] at j
  exact le_of_mul_le_mul_right (by rw [add_mul,add_mul,one_mul]; exact j) hp

theorem Matched.strict (a : Matched U μ ν f g)
    (free : U.toFilter ≤ atTop) (pair : Coupled U τ μ ν F G) (pr : Preserves U τ ν G)
    {H E : Set (Space T)} {P : Space T → I} (u : I)
    (h : Good U τ H) (hp : 0 < mass U τ H) (e : Good U τ E)
    (p : ∀ i, Good U τ (fiber P i)) (eq : ∀ i, mass U τ (fiber P i) = mass U ν (fiber g i))
    (test : Independent U τ E H)
    (testE : ∀ i, Independent U τ E (H ∩ lift G ⁻¹' fiber g i))
    (testP : ∀ i j, Independent U τ (fiber P i) (H ∩ lift G ⁻¹' fiber g j))
    (outside : ∀ x ∈ H, g (lift G x) ≠ u)
    (forced : ∀ x ∈ H, x ∈ E →
      f (lift F x) = g (lift G x) ∧ P x ≠ u ∧ P x ≠ g (lift G x)) :
    mass U τ (fiber P u) + mass U τ E < 1 := by
  rcases (nn U τ E).eq_or_lt with ze|ep
  · have d : Disjoint H (lift G ⁻¹' fiber g u) :=
      Set.disjoint_left.mpr (fun x i j => outside x i j)
    have k := cap U τ (H ∪ lift G ⁻¹' fiber g u)
    rw [h.add (pr.good (a.right u)) d,pr.mass_eq (a.right u)] at k
    rw [eq,← ze]
    linarith only [hp,k]
  have k : 0 < mass U τ (E ∩ H) := by rw [show mass U τ (E ∩ H) = _ from test]; exact mul_pos ep hp
  obtain ⟨i,r,s⟩ := a.atom free pair pr (e.inter h) k (fun x j => (forced x j.2 j.1).1)
  have t := s.trans_le (mono U τ (show (E ∩ H) ∩ lift G ⁻¹' fiber g i ⊆
      H ∩ lift G ⁻¹' fiber g i from fun _ l => ⟨l.1.2,l.2⟩))
  obtain ⟨x,l⟩ := Good.witness t
  have ne : u ≠ i := fun w => outside x l.1 (w.symm ▸ l.2)
  have b := three_cost (h.inter (pr.good (a.right i))) t (p u) (p i) e
    (testP _ i) (testP _ i) (testE i) (fiber_disjoint P u i ne)
    (fun y j q w => (forced y j.1 w).2.1 q)
    (fun y j q w => (forced y j.1 w).2.2 (Eq.trans q (Eq.symm j.2)))
  rw [eq i] at b
  linarith only [r,b]

end
end Erdos104.Sandwich
/-! Incidence at the limit: paired reciprocal cuts and the obstruction
to matching just one coordinate at a fine depth. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
noncomputable section
variable {K : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {x y z w c d p q : Space K}

theorem High.add (g : High U v m h a x) (j : High U v m h a y)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) : High U v m h a (x+y) := by
  simpa only [zero_sub,sub_neg_eq_add] using g.sub (high_zero.sub j pos) pos

theorem ClosedCut.add (g : ClosedCut U v m h a x) (j : ClosedCut U v m h a y) :
    ClosedCut U v m h a (x+y) := by
  intro b l
  exact ((g b l).and (j b l)).mono fun _ u => inside_add u.1 u.2

theorem ClosedCut.trans (g : ClosedCut U v m h a (x-y)) (j : ClosedCut U v m h a (y-z)) :
    ClosedCut U v m h a (x-z) := by
  simpa only [sub_add_sub_cancel] using g.add j

theorem ClosedCut.swap (g : ClosedCut U v m h a (x-y))
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) : ClosedCut U v m h a (y-x) := by
  simpa only [zero_sub,neg_sub] using (high_zero.closed pos).sub g pos

theorem Exact.move (g : Exact U v m h a x) (j : High U v m h a (y-x))
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) : Exact U v m h a y := by
  constructor
  · simpa only [sub_add_cancel] using (j.closed pos).add g.1
  · intro y'
    exact g.2 (by simpa only [sub_sub_cancel] using y'.sub j pos)

def Incident (U : Ultrafilter ℕ) (x y c d : Space K) : Prop :=
  ∀ᶠ n in U.toFilter, (x n-c n)*(y n-d n)=1

theorem Incident.swap (f : Incident U x y c d) : Incident U y x d c :=
  f.mono fun _ t => (mul_comm _ _).trans t

theorem Incident.integral (f : Incident U x y c d) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (n : ¬ High U v m h a (x-c)) : ClosedCut U v (-m) h (-a) (y-d) := by
  intro s lt
  let r := (a-s)/2
  have u := Ultrafilter.eventually_not.mpr
    (fun w => n ⟨r,by unfold r; linarith only [lt],w⟩)
  filter_upwards [u,pos,f] with i l t e
  by_contra b
  have g := K1.away_mul l b
  simp only [Pi.sub_apply,Pi.neg_apply,e] at g
  apply g
  right
  rw [(v i).one,Int.cast_zero]
  have w : r+s < 0 := by unfold r; linarith only [lt]
  linarith only [mul_neg_of_neg_of_pos w t]

theorem Incident.exclusive (f : Incident U x y c d) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (b : ClosedCut U v (-m) h (-a) (y-d)) : ¬ High U v m h a (x-c) := by
  intro hx
  have g := hx.scale b
  rw [add_neg_cancel,add_neg_cancel] at g
  obtain ⟨s,p,e⟩ := g
  obtain ⟨i,u,w,l⟩ := (e.and (pos.and f)).exists
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,zero_add,l] at u
  have h := u.resolve_left one_ne_zero
  rw [(v i).one,Int.cast_zero] at h
  exact h.not_ge (mul_pos p w).le

theorem Incident.reciprocal (f : Incident U x y c d) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    High U v m h a (x-c) ↔ ¬ClosedCut U v (-m) h (-a) (y-d) :=
  ⟨fun e b => f.exclusive pos b e,fun b => by_contra fun w => b (f.integral pos w)⟩

theorem Incident.transfer (f : Incident U x y c d) (g : Incident U z w c d)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nn : 0 ≤ t)
    (close : High U v m h (a+t) (x-z)) (near : ClosedCut U v (-m) h (-a) (y-d)) :
    High U v (-m) h (-a+t) (y-w) := by
  have b := f.exclusive pos near
  have k := g.integral pos (fun e => b ((close.lower (le_add_of_nonneg_right nn)).trans e pos))
  have l := close.scale k
  rw [add_neg_cancel,show a+t+-a=t by ring] at l
  have u : High U v 0 h t ((y-w)*(x-c)) := by
    apply (high_zero.sub l pos).congr
    filter_upwards [f,g] with i s r
    simp only [Pi.zero_apply,Pi.mul_apply,Pi.sub_apply]
    linear_combination r - s
  apply High.peel (y:=x-c) _ b
  rw [neg_add_cancel,show -a+t+a=t by ring]
  exact u

theorem Incident.obstruction (f : Incident U x y c d) (g : Incident U z w c d)
    (j : Incident U p q c d) (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nn : 0 ≤ t)
    (close : High U v m h (a+t) (x-z)) (failure : ¬High U v (-m) h (-a+t) (y-w)) :
    High U v m h a (p-x) ∨ ¬ClosedCut U v (-m) h (-a) (q-y) := by
  have bad : ¬ClosedCut U v (-m) h (-a) (y-d) :=
    fun e => failure (f.transfer g pos nn close e)
  have x' := (f.reciprocal pos).2 bad
  by_cases y' : ClosedCut U v (-m) h (-a) (q-y)
  · have p' := (j.reciprocal pos (v:=v) (m:=m) (a:=a)).2
      (fun e => bad ((y'.swap pos).trans e))
    exact Or.inl (p'.trans (x'.swap pos) pos)
  exact Or.inr y'

/-- The exact polynomial identity eliminates both reciprocal denominators.
The identity holds for actual incidences with no division or genericity. -/
theorem Incident.square (f : Incident U x y c d) (g : Incident U z w c d) :
    ∀ᶠ n in U.toFilter, ((x n-c n)+(z n-c n))*((x n-c n)+(z n-c n))*(y n-w n) =
      (x n-z n)*((x n-z n)*(y n-w n)-4) := by
  filter_upwards [f,g] with i u q
  linear_combination 4*(z i-c i)*u - 4*(x i-c i)*q

theorem Incident.midpoint (f : Incident U x y c d) (g : Incident U z w c d)
    (u : ClosedCut U v m h a (x-z)) (b : ¬High U v (-m) h (-a) (y-w))
    (r : High U v 0 h (2*t) ((x-z)*(y-w)-4)) :
    High U v m h (a+t) ((x-c)+(z-c)) := by
  have l := r.scale u
  have k : High U v (m+m) h ((a+t)+(a+t)) (((x-c)+(z-c))*((x-c)+(z-c))) := by
    apply High.peel (y:=y-w) _ b
    rw [show m+m+-m=0+m by abel,show a+t+(a+t)+-a=2*t+a by ring]
    apply l.congr
    filter_upwards [f.square g] with i j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply]
    exact (mul_comm _ _).trans j.symm
  exact by_contra (fun e => e (k.peel e))

theorem Incident.midpoint_not (f : Incident U x y c d) (g : Incident U z w c d)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (u : Exact U v m h a (x-z)) (b : ¬High U v (-m) h (-a) (y-w))
    (r : High U v 0 h 0 ((x-z)*(y-w)-4)) :
    ¬ High U v m h a (x-c) := by
  have l := f.midpoint (t:=0) g u.1 b (by simpa only [mul_zero] using r)
  rw [add_zero] at l
  intro e
  have z' := l.sub e pos
  rw [add_sub_cancel_left] at z'
  exact u.2 (e.trans (z'.swap pos) pos)

theorem Incident.exile (f : Incident U x y c d) (g : Incident U z w c d)
    (j : Incident U p q c d) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (u : Exact U v m h a (x-z)) (b : ¬High U v (-m) h (-a) (y-w))
    (r : High U v 0 h 0 ((x-z)*(y-w)-4))
    (out : ¬ClosedCut U v (-m) h (-a) (q-y)) :
    High U v m h a (p+p-x-z) ∧ ¬High U v m h a (p-x) ∧ ¬High U v m h a (p-z) := by
  have e := f.midpoint_not g pos u b r
  have y' := f.integral pos e
  have k := (j.reciprocal pos (v:=v) (m:=m) (a:=a)).2
    (fun w => out (w.trans (y'.swap pos)))
  have l := f.midpoint (t:=0) g u.1 b (by simpa only [mul_zero] using r)
  rw [add_zero] at l
  refine ⟨?_,fun f => e ((f.swap pos).trans k pos),?_⟩
  · rw [show p+p-x-z=(p-c+(p-c))-(x-c+(z-c)) by abel]
    exact (k.add k pos).sub l pos
  · intro w
    have n := l.sub ((w.swap pos).trans k pos) pos
    rw [add_sub_cancel_right] at n
    exact e n

end
end Erdos104.Sandwich
/-! A disk minus all its positive fine classes is again a valid test
for the opposite coordinate inside one role. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet Finset
open scoped Classical
noncomputable section
variable {X K : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {U : Ultrafilter ℕ} {μ : ∀ n, Law (X n)}
    {I : Type} {g : Space X → I} {A B D : Set (Space X)}

theorem Independent.subtract (a : Independent U μ A B) (b : Independent U μ A D)
    (e : Good U μ A) (k : Good U μ B) (f : Good U μ D) (s : D ⊆ B) :
    Independent U μ A (B \ D) := by
  have l : A ∩ (B \ D) = (A ∩ B) \ (A ∩ D) := by ext x; simp; tauto
  unfold Independent
  rw [l,(e.inter k).subtract (e.inter f) (Set.inter_subset_inter_right _ s),a,b,k.subtract f s,mul_sub]

theorem Independent.union_parts {L : Set I} {P : I → Set (Space X)}
    (free : U.toFilter ≤ atTop) (small : L.Countable)
    (e : Good U μ A) (b : ∀ i, Good U μ (P i))
    (d : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (k : ∀ i, Independent U μ A (P i)) :
    Independent U μ A (⋃ i ∈ L, P i) := by
  rcases L.eq_empty_or_nonempty with z|s
  · rw [z]; simp [Independent,empty]
  obtain ⟨f,rfl⟩ := small.exists_eq_range s
  let F := fun j : ℕ => Sandwich.pieces P ((range j).image f)
  have h : Monotone F := by
    rintro i j u x ⟨w,t,r⟩
    exact ⟨w,image_mono f (range_mono u) t,r⟩
  have eq : (⋃ i ∈ Set.range f, P i) = ⋃ j, F j := by
    ext x
    rw [Set.biUnion_range]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,t⟩
      exact ⟨i+1,f i,mem_image_of_mem _ (mem_range.mpr (lt_add_one i)),t⟩
    · rintro ⟨j,w,t,r⟩
      obtain ⟨u,_,rfl⟩ := mem_image.mp t
      exact ⟨u,r⟩
  have good (j) : Good U μ (F j) := (disjoint_sum b d _).1
  have t := increasing free (fun j => e.inter (good j))
    (fun _ _ r => Set.inter_subset_inter_right _ (h r))
  have l := (increasing free good h).const_mul (mass U μ A)
  unfold Independent
  rw [eq,Set.inter_iUnion]
  exact tendsto_nhds_unique_of_eventuallyEq t l
    (Eventually.of_forall fun j => Independent.pieces e b d k ((range j).image f))

theorem Independent.diffuse (a : Independent U μ A B)
    (free : U.toFilter ≤ atTop) (e : Good U μ A) (b : Good U μ B)
    (class_good : ∀ i, Good U μ (fiber g i)) (test : ∀ i, Independent U μ A (fiber g i))
    (stable : ∀ i j, g i = g j → i ∈ B → j ∈ B) :
    Independent U μ A (B \ live U μ g) := by
  have h (i) : Independent U μ A (B ∩ fiber g i) := by
    rcases (B ∩ fiber g i).eq_empty_or_nonempty with z|⟨x,k,l⟩
    · rw [z]; simp [Independent,empty]
    have j : fiber g i ⊆ B := fun y p => stable x y (Eq.trans l (Eq.symm p)) k
    rw [Set.inter_eq_right.mpr j]
    exact test i
  have q : Independent U μ A (B ∩ live U μ g) := by
    rw [live_eq,Set.inter_iUnion]
    simp only [Set.inter_iUnion]
    exact Independent.union_parts free (positives_countable class_good (fiber_disjoint g))
      e (fun i => b.inter (class_good i))
      (fun i j n => (fiber_disjoint g i j n).mono Set.inter_subset_right Set.inter_subset_right) h
  have l : B \ live U μ g = B \ (B ∩ live U μ g) := by ext; simp
  rw [l]
  exact a.subtract q e b (b.inter (live_good free class_good)) Set.inter_subset_left

variable [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)}
    {m k h : ℕ → ℝ} {p q : ∀ n, X n → K n} {a b t : ℝ}

def diffuse (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (v : ∀ n, LocalOrder (K n))
    (k h : ℕ → ℝ) (b t : ℝ) (q : ∀ n, X n → K n) (j : Set (Space K)) :=
  fiber (label U v k h .closed b q) j \ live U μ (label U v k h .strict (b+t) q)

theorem diffuse_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (j : Set (Space K)) : Good U μ (diffuse U μ v k h b t q j) :=
  (good_fiber free pos _).diff (live_good free (good_fiber free pos))

theorem TwoDisks.diffuse (test : TwoDisks U μ v m k h p q)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (i j : Set (Space K)) :
    Independent U μ (fiber (label U v m h .strict a p) i)
      (Sandwich.diffuse U μ v k h b t q j) := by
  apply Independent.diffuse (test.classes free pos _ _) free
    (good_fiber free pos _) (good_fiber free pos _) (good_fiber free pos) (test.classes free pos _)
  intro x y e k
  have l := ((label_high pos).mp e).lower (le_add_of_nonneg_right nt)
  exact Eq.trans ((ball_eq (d:=.closed) pos _ _).mpr ((l.swap pos).closed pos)) k

end
end Erdos104.Sandwich
/-! Coarse geometry of the full one-role rectangle containing a fine
state hit.  No tests conditional on the diameter subevent are needed. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {x y z w c d p q u l : Space K}

structure Coarse (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (x y z w : Space K) : Prop where
  one : Exact U v m h a (x-z)
  two : Exact U v (-m) h (-a) (y-w)
  near : High U v 0 h 0 ((x-z)*(y-w)-4)

theorem Coarse.move (j : Coarse U v m h a x y z w) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (k : High U v m h a (u-x)) (b : High U v (-m) h (-a) (l-y)) :
    Coarse U v m h a u l z w := by
  have o : Exact U v m h a (u-z) :=
    j.one.move (by rw [sub_sub_sub_cancel_right]; exact k) pos
  have g : Exact U v (-m) h (-a) (l-w) :=
    j.two.move (by rw [sub_sub_sub_cancel_right]; exact b) pos
  have q := k.scale j.two.1
  have r := b.scale o.1
  rw [add_neg_cancel,add_neg_cancel] at q
  rw [neg_add_cancel,neg_add_cancel] at r
  refine ⟨o,g,?_⟩
  rw [show (u-z)*(l-w)-4=(x-z)*(y-w)-4+(u-x)*(y-w)+(l-y)*(u-z) by ring]
  exact (j.near.add q pos).add r pos

theorem Coarse.flip (j : Coarse U v m h a x y z w) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Coarse U v m h a z w x y := by
  refine ⟨⟨j.one.1.swap pos, fun e => j.one.2 (e.swap pos)⟩,
    ⟨j.two.1.swap pos, fun e => j.two.2 (e.swap pos)⟩,?_⟩
  rw [show (z-x)*(w-y)-4 = (x-z)*(y-w)-4 by ring]
  exact j.near

theorem Coarse.axes (j : Coarse U v m h a x y z w) :
    Coarse U v (-m) h (-a) y x w z := by
  refine ⟨j.two,?_,?_⟩
  · rw [neg_neg,neg_neg]
    exact j.one
  · rw [mul_comm]; exact j.near

theorem Coarse.exile (j : Coarse U v m h a x y z w)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (k : High U v m h a (u-x)) (b : High U v (-m) h (-a) (l-y))
    (f : Incident U u l c d) (g : Incident U z w c d) (r : Incident U p q c d)
    (out : ¬ClosedCut U v (-m) h (-a) (q-y)) :
    High U v m h a (p+p-x-z) ∧ ¬High U v m h a (p-x) ∧ ¬High U v m h a (p-z) := by
  have t := j.move pos k b
  have e := f.exile g r pos t.one t.two.2 t.near
    (fun h => out (h.trans (b.closed pos)))
  refine ⟨?_,fun p => e.2.1 (p.trans (k.swap pos) pos),e.2.2⟩
  rw [show p+p-x-z=p+p-u-z+(u-x) by abel]
  exact e.1.add k pos

variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {P Q : ∀ n, X n → K n} {R S : ∀ n, Y n → K n}
    {H : Set (Space (ProdSeq X Y))}

def across (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (x y : Space K) (R S : ∀ n, Y n → K n) :=
  {i | Coarse U v m h a x y (lift R i) (lift S i)}

def around (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (x y : Space K) (P Q : ∀ n, X n → K n) :=
  {i | High U v m h a (lift P i-x) ∧ High U v (-m) h (-a) (lift Q i-y)}

theorem across_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Good U ν (across U v m h a x y R S) := by
  have e : across U v m h a x y R S =
      {i | Exact U v m h a (x-lift R i)} ∩
      ({i | Exact U v (-m) h (-a) (y-lift S i)} ∩
      {i | High U v 0 h 0 ((x-lift R i)*(y-lift S i)-4)}) := by
    ext i
    exact ⟨fun r => ⟨r.1,r.2,r.3⟩,fun r => ⟨r.1,r.2.1,r.2.2⟩⟩
  rw [e]
  exact (good_exact ν pos v m (fun n j => x n-R n j) free a).inter
    ((good_exact ν pos v (-m) (fun n j => y n-S n j) free (-a)).inter
     (good_high ν pos v 0 (fun n j => (x n-R n j)*(y n-S n j)-4) free 0))

theorem around_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Good U μ (around U v m h a x y P Q) :=
  (good_high μ pos v m (centered P x) free a).inter
    (good_high μ pos v (-m) (centered Q y) free (-a))

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem fine_around (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    {i j : Space X} (e : fine U v m h a t P Q i = fine U v m h a t P Q j) :
    i ∈ around U v m h a (lift P j) (lift Q j) P Q := by
  have b := (label_high (v:=v) (m:=m) (a:=a+t) (p:=P) (i:=i) (j:=j)
    pos).mp (congrArg Prod.fst e)
  have c := (label_high (v:=v) (m:=-m) (a:=-a+t) (p:=Q) (i:=i) (j:=j)
    pos).mp (congrArg Prod.snd e)
  exact ⟨b.lower (le_add_of_nonneg_right nt),c.lower (le_add_of_nonneg_right nt)⟩

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem coarse_hit (inc : H ⊆ event U (nearFour v h P Q R S) ∩ Twin U v m h P Q R S a)
    {i : Space (ProdSeq X Y)} (e : i ∈ H) :
    Coarse U v m h a (lift P (lift (fst X Y) i)) (lift Q (lift (fst X Y) i))
      (lift R (lift (snd X Y) i)) (lift S (lift (snd X Y) i)) := by
  have j := inc e
  refine ⟨j.2.1,j.2.2,2,by norm_num,?_⟩
  simp only [Pi.zero_apply,zero_add]
  exact j.1

theorem anchor_left (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (inc : H ⊆ event U (nearFour v h P Q R S) ∩ Twin U v m h P Q R S a)
    {i : CellKey K} (hp : 0 < mass U σ (H ∩ leftPart Y (fine U v m h a t P Q) i)) :
    ∃ u, fine U v m h a t P Q u = i ∧
      0 < mass U σ (rect (around U v m h a (lift P u) (lift Q u) P Q)
        (across U v m h a (lift P u) (lift Q u) R S)) := by
  obtain ⟨e,j⟩ := Good.witness hp
  let u := lift (fst X Y) e
  refine ⟨u,j.2,hp.trans_le (mono U σ ?_)⟩
  rintro z ⟨hz,k⟩
  have b := fine_around (v:=v) (m:=m) (a:=a) (P:=P) (Q:=Q) (i:=lift (fst X Y) z)
    (j:=u) pos nt (Eq.trans k (Eq.symm j.2))
  exact ⟨b,(coarse_hit inc hz).move pos (b.1.swap pos) (b.2.swap pos)⟩

theorem anchor_right (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (inc : H ⊆ event U (nearFour v h P Q R S) ∩ Twin U v m h P Q R S a)
    {i : CellKey K} (hp : 0 < mass U σ (H ∩ rightPart X (fine U v m h a t R S) i)) :
    ∃ u, fine U v m h a t R S u = i ∧
      0 < mass U σ (rect (across U v m h a (lift R u) (lift S u) P Q)
        (around U v m h a (lift R u) (lift S u) R S)) := by
  obtain ⟨e,j⟩ := Good.witness hp
  let u := lift (snd X Y) e
  refine ⟨u,j.2,hp.trans_le (mono U σ ?_)⟩
  rintro z ⟨hz,k⟩
  have b := fine_around (v:=v) (m:=m) (a:=a) (P:=R) (Q:=S) (i:=lift (snd X Y) z)
    (j:=u) pos nt (Eq.trans k (Eq.symm j.2))
  exact ⟨((coarse_hit inc hz).flip pos).move pos (b.1.swap pos) (b.2.swap pos),b⟩

end
end Erdos104.Sandwich
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X Y T : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a : ℝ} {x y : Space K}
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {τ : ∀ n, Law (T n)}
    {F : ∀ n, T n → X n} {G : ∀ n, T n → Y n}
    {P Q : ∀ n, X n → K n} {R S : ∀ n, Y n → K n}
    {L : Space T → Set (Space K)}
    {H E : Set (Space T)}

theorem Coarse.strict (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (pair : Coupled U τ μ ν F G) (pr : Preserves U τ ν G)
    (gh : Good U τ H) (hp : 0 < mass U τ H) (e : Good U τ E)
    (obs : ∀ t, L t = ball U v m h .strict a (lift P (lift F t)))
    (out : ∀ t ∈ E, ¬ClosedCut U v (-m) h (-a) (lift Q (lift F t)-y))
    (p : ∀ i, Good U τ (fiber L i))
    (eq : ∀ i, mass U τ (fiber L i) = mass U ν (fiber (label U v m h .strict a R) i))
    (test : Independent U τ E H)
    (testE : ∀ i, Independent U τ E (H ∩ lift G ⁻¹' fiber (label U v m h .strict a R) i))
    (testP : ∀ i j, Independent U τ (fiber L i)
      (H ∩ lift G ⁻¹' fiber (label U v m h .strict a R) j))
    (region : ∀ t ∈ H, lift G t ∈ across U v m h a x y R S)
    (data : ∀ t ∈ H, ∃ u l c d, High U v m h a (u-x) ∧ High U v (-m) h (-a) (l-y) ∧
      Incident U u l c d ∧ Incident U (lift R (lift G t)) (lift S (lift G t)) c d ∧
      Incident U (lift P (lift F t)) (lift Q (lift F t)) c d) :
    mass U τ (fiber L (ball U v m h .strict a x)) + mass U τ E < 1 := by
  let J : ∀ n, X n → K n := fun n z => P n z + P n z - x n
  apply (matched_labels (p:=J) (v:=v) (m:=m) (d:=.strict) (a:=a) (r:=R)
    free pos).strict free pair pr _ gh hp e p eq test testE testP
  · intro t k l
    have b : High U v m h a (lift R (lift G t)-x) :=
      (ball_eq (d:=.strict) pos _ _).mp l
    exact (region t k).one.2 (b.swap pos)
  · intro t k b
    obtain ⟨u,l,c,d,o,n,g,j,r⟩ := data t k
    have w := (region t k).exile pos o n g j r (out t b)
    rw [obs]
    exact ⟨(ball_eq (d:=.strict) pos _ _).mpr w.1,
      fun z => w.2.1 ((ball_eq (d:=.strict) pos _ _).mp z),
      fun z => w.2.2 ((ball_eq (d:=.strict) pos _ _).mp z)⟩

end
end Erdos104.Sandwich
/-! Turning the strict budget into a compulsory two-axis match
on every positive rectangle meeting the single-axis conditions. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X Y T : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {a t : ℝ} {x y : Space K}
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {τ : ∀ n, Law (T n)}
    {F : ∀ n, T n → X n} {G : ∀ n, T n → Y n}
    {P Q : ∀ n, X n → K n} {R S : ∀ n, Y n → K n}
    {A B H : Set (Space T)}

theorem must_remain (strict : mass U τ A + mass U τ B < 1)
    (ag : Good U τ A) (bg : Good U τ B) (hg : Good U τ H) (hp : 0 < mass U τ H)
    (ta : Independent U τ A H) (tb : Independent U τ B H) :
    0 < mass U τ (H \ (A ∪ B)) := by
  have c := (ag.inter hg).subadd (bg.inter hg)
  rw [ta,tb,← Set.union_inter_distrib_right, Set.inter_comm] at c
  have d := ((ag.union bg).inter hg).subadd (hg.diff (ag.union bg))
  rw [Set.inter_comm, Set.inter_union_sdiff] at d
  linarith only [d,c,mul_lt_mul_of_pos_right strict hp]

theorem force_geometry {p q r s u w c d : Space K}
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (f : Incident U p q c d) (g : Incident U r s c d) (j : Incident U u w c d)
    (px : High U v m h (a+t) (p-x)) (rx : High U v m h (a+t) (r-x))
    (sy : ClosedCut U v (-m) h (-a) (s-y))
    (ua : ¬High U v m h a (u-x)) (wb : ClosedCut U v (-m) h (-a) (w-y)) :
    High U v (-m) h (-a+t) (q-s) := by
  have e := rx.trans (px.swap pos) pos
  by_contra b
  rcases g.obstruction f j pos nt e (fun h => b (h.swap pos)) with i|i
  · exact ua (i.trans (rx.lower (le_add_of_nonneg_right nt)) pos)
  · exact i (wb.trans (sy.swap pos))

def Enforced (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a t : ℝ) (x y : Space K) (P Q : ∀ n, X n → K n) (R S : ∀ n, Y n → K n)
    (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n)
    (A B H : Set (Space T)) :=
  ∀ i ∈ H, i ∉ A → i ∉ B → ∃ u w c d,
    Incident U (lift P (lift F i)) (lift Q (lift F i)) c d ∧
    Incident U (lift R (lift G i)) (lift S (lift G i)) c d ∧ Incident U u w c d ∧
    High U v m h (a+t) (lift P (lift F i)-x) ∧ High U v m h (a+t) (lift R (lift G i)-x) ∧
    ClosedCut U v (-m) h (-a) (lift S (lift G i)-y) ∧
    ¬High U v m h a (u-x) ∧ ClosedCut U v (-m) h (-a) (w-y)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] in
theorem Enforced.forced (e : Enforced U v m h a t x y P Q R S F G A B H)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (i : Space T) (hi : i ∈ H \ (A ∪ B)) :
    label U v (-m) h .strict (-a+t) Q (lift F i) =
      label U v (-m) h .strict (-a+t) S (lift G i) := by
  obtain ⟨u,w,c,d,f,g,j,p,r,s,b,k⟩ :=
    e i hi.1 (fun l => hi.2 (Or.inl l)) (fun l => hi.2 (Or.inr l))
  exact (ball_eq (d:=.strict) pos _ _).mpr (force_geometry pos nt f g j p r s b k)

theorem Enforced.atom (e : Enforced U v m h a t x y P Q R S F G A B H)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (pair : Coupled U τ μ ν F G) (pr : Preserves U τ ν G)
    (strict : mass U τ A + mass U τ B < 1)
    (ag : Good U τ A) (bg : Good U τ B) (hg : Good U τ H) (hp : 0 < mass U τ H)
    (ta : Independent U τ A H) (tb : Independent U τ B H) :
    ∃ i, 0 < mass U ν (fiber (label U v (-m) h .strict (-a+t) S) i) ∧
      0 < mass U τ (H ∩ lift G ⁻¹' fiber (label U v (-m) h .strict (-a+t) S) i) := by
  have b := must_remain strict ag bg hg hp ta tb
  obtain ⟨i,u,k⟩ := (matched_labels free pos).atom free pair pr
    (hg.diff (ag.union bg)) b (e.forced pos nt)
  exact ⟨i,u,k.trans_le (mono U τ fun _ l => ⟨l.1.1,l.2⟩)⟩

/-- The link between the two observed events and actual incidences.
The omitted role is *only* tested in these two single coordinates. -/
def Scene (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (x y : Space K) (P Q : ∀ n, X n → K n) (R S : ∀ n, Y n → K n)
    (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n)
    (A B : Set (Space T)) :=
  ∀ i, ∃ u w c d,
    Incident U (lift P (lift F i)) (lift Q (lift F i)) c d ∧
    Incident U (lift R (lift G i)) (lift S (lift G i)) c d ∧ Incident U u w c d ∧
    (i ∉ A → ¬High U v m h a (u-x)) ∧ (i ∉ B → ClosedCut U v (-m) h (-a) (w-y))

def insideClass (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (x : Space K) (P : ∀ n, X n → K n) :=
  fiber (label U v m h .strict a P) (ball U v m h .strict a x)

def suspect (U : Ultrafilter ℕ) (ν : ∀ n, Law (Y n)) (v : ∀ n, LocalOrder (K n))
    (m h : ℕ → ℝ) (a t : ℝ) (x y : Space K) (R S : ∀ n, Y n → K n) :=
  insideClass U v m h (a+t) x R ∩
    diffuse U ν v (-m) h (-a) t S (ball U v (-m) h .closed (-a) y)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem inside_class (pos : ∀ᶠ n in U.toFilter, 0 < h n) {i : Space X} :
    i ∈ insideClass U v m h a x P ↔ High U v m h a (lift P i-x) :=
  ball_eq (d:=.strict) pos _ _

def suspectRecord (U : Ultrafilter ℕ) (ν : ∀ n, Law (Y n)) (v : ∀ n, LocalOrder (K n))
    (m h : ℕ → ℝ) (a t : ℝ) (x y : Space K) (P : ∀ n, X n → K n)
    (R S : ∀ n, Y n → K n) (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n) :=
  lift F ⁻¹' insideClass U v m h (a+t) x P ∩ lift G ⁻¹' suspect U ν v m h a t x y R S

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Nonempty (Y n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] in
theorem Scene.suspect_enforced (s : Scene U v m h a x y P Q R S F G A B)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Enforced U v m h a t x y P Q R S F G A B (suspectRecord U ν v m h a t x y P R S F G) := by
  intro i e u w
  obtain ⟨p,q,c,d,f,g,h,j,k⟩ := s i
  exact ⟨p,q,c,d,f,g,h,(inside_class pos).mp e.1,(inside_class pos).mp e.2.1,
    (ball_eq (d:=.closed) pos _ _).mp e.2.2.1,j u,k w⟩

theorem Scene.no_diffuse (s : Scene U v m h a x y P Q R S F G A B)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    (pair : Coupled U τ μ ν F G) (pf : Preserves U τ μ F) (pr : Preserves U τ ν G)
    (strict : mass U τ A + mass U τ B < 1) (ag : Good U τ A) (bg : Good U τ B)
    (ta : Independent U τ A (suspectRecord U ν v m h a t x y P R S F G))
    (tb : Independent U τ B (suspectRecord U ν v m h a t x y P R S F G))
    (cross : Independent U τ (lift F ⁻¹' insideClass U v m h (a+t) x P)
      (lift G ⁻¹' suspect U ν v m h a t x y R S))
    (within : TwoDisks U ν v m (-m) h R S)
    (p : 0 < mass U μ (insideClass U v m h (a+t) x P))
    (q : 0 < mass U ν (insideClass U v m h (a+t) x R)) :
    mass U ν (diffuse U ν v (-m) h (-a) t S (ball U v (-m) h .closed (-a) y)) ≤ 0 := by
  by_contra! d
  have xg : Good U μ (insideClass U v m h (a+t) x P) := good_fiber free pos _
  have yg : Good U ν (suspect U ν v m h a t x y R S) :=
    (good_fiber free pos _).inter (diffuse_good free pos _)
  have yp : 0 < mass U ν (suspect U ν v m h a t x y R S) := by
    unfold suspect insideClass
    rw [within.diffuse free pos nt]
    exact mul_pos q d
  have hp : 0 < mass U τ (suspectRecord U ν v m h a t x y P R S F G) := by
    unfold suspectRecord
    rw [cross,pf.mass_eq xg,pr.mass_eq yg]
    exact mul_pos p yp
  obtain ⟨i,ip,r⟩ := (s.suspect_enforced pos).atom free pos nt pair pr strict ag bg
    ((pf.good xg).inter (pr.good yg)) hp ta tb
  obtain ⟨z,f,g⟩ := Good.witness r
  exact f.2.2.2 (by
    change 0 < mass U ν (fiber (label U v (-m) h .strict (-a+t) S)
      (label U v (-m) h .strict (-a+t) S (lift G z)))
    change label U v (-m) h .strict (-a+t) S (lift G z) = i at g
    rwa [g])

end
end Erdos104.Sandwich
/-! Positive portions of the diameter event contain full state pairs
once the opposite-endpoint diffuse bound is available. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {X Y K : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] {U : Ultrafilter ℕ}
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {p q : ∀ n, X n → K n} {r s : ∀ n, Y n → K n}
    {H : Set (Space (ProdSeq X Y))} {a t C : ℝ}

theorem nonnull_inter {A B : Set (Space X)} (a : Good U μ A) (b : Good U μ B)
    (p : 0 < mass U μ A) (n : mass U μ (A \ B) ≤ 0) :
    0 < mass U μ (A ∩ B) := by
  have c := (a.inter b).subadd (a.diff b)
  rw [Set.inter_union_sdiff] at c
  linarith only [n,p,c]

theorem left_full (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (lt : t < 2) (hH : Good U σ H) (hp : 0 < mass U σ H)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a)
    {i : Set (Space K)} (inside : H ⊆ leftPart Y (label U v (-m) h .closed (-a) q) i)
    (d : mass U μ (diffuse U μ v (-m) h (-a) t q i) ≤ 0) :
    ∃ k, 0 < mass U σ (H ∩ leftPart Y (fine U v m h a t p q) k) := by
  let L := label U v (-m) h .strict (-a+t) q
  have g : ∀ i, Good U μ (fiber L i) := good_fiber free pos
  have a' := live_good free g
  have n : mass U σ (H \ lift (fst X Y) ⁻¹' live U μ L) ≤ 0 := by
    have e : H \ lift (fst X Y) ⁻¹' live U μ L ⊆
        lift (fst X Y) ⁻¹' diffuse U μ v (-m) h (-a) t q i :=
      fun _ j => ⟨inside j.1,j.2⟩
    apply (mono U σ e).trans
    apply (dom.mass_le hc.le _).trans
    rw [(first U μ ν).mass_eq (diffuse_good free pos i)]
    exact (mul_le_mul_of_nonneg_left d hc.le).trans_eq (mul_zero _)
  have r := nonnull_inter hH (dom.good hc ((first U μ ν).good a')) hp n
  obtain ⟨j,_,e⟩ := live_pull (t:=lift (fst X Y)) free g (leftPart_good dom hc g) hH r
  obtain ⟨k,_,f⟩ := fine_left dom hc free pos lt hH (flip_twin inc) e
  have eq : leftPart Y (fine U v (-m) h (-a) t q p) (j,k) =
      leftPart Y (fine U v m h a t p q) (k,j) := by
    ext x
    simp only [leftPart,fine_eq,neg_neg,Set.inter_comm]
  rw [eq] at f
  exact ⟨(k,j),f⟩

theorem right_full (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (lt : t < 2) (hH : Good U σ H) (hp : 0 < mass U σ H)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a)
    {i : Set (Space K)} (inside : H ⊆ rightPart X (label U v (-m) h .closed (-a) s) i)
    (d : mass U ν (diffuse U ν v (-m) h (-a) t s i) ≤ 0) :
    ∃ k, 0 < mass U σ (H ∩ rightPart X (fine U v m h a t r s) k) := by
  let L := label U v (-m) h .strict (-a+t) s
  have g : ∀ i, Good U ν (fiber L i) := good_fiber free pos
  have a' := live_good free g
  have n : mass U σ (H \ lift (snd X Y) ⁻¹' live U ν L) ≤ 0 := by
    have e : H \ lift (snd X Y) ⁻¹' live U ν L ⊆
        lift (snd X Y) ⁻¹' diffuse U ν v (-m) h (-a) t s i :=
      fun _ j => ⟨inside j.1,j.2⟩
    apply (mono U σ e).trans
    apply (dom.mass_le hc.le _).trans
    rw [(second U μ ν).mass_eq (diffuse_good free pos i)]
    exact (mul_le_mul_of_nonneg_left d hc.le).trans_eq (mul_zero _)
  have r' := nonnull_inter hH (dom.good hc ((second U μ ν).good a')) hp n
  obtain ⟨j,_,e⟩ := live_pull (t:=lift (snd X Y)) free g (rightPart_good dom hc g) hH r'
  obtain ⟨k,_,f⟩ := fine_right dom hc free pos lt hH (flip_twin inc) e
  have eq : rightPart X (fine U v (-m) h (-a) t s r) (j,k) =
      rightPart X (fine U v m h a t r s) (k,j) := by
    ext x
    simp only [rightPart,fine_eq,neg_neg,Set.inter_comm]
  rw [eq] at f
  exact ⟨(k,j),f⟩

def PairBox (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (a t : ℝ)
    (p q : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) (i j : CellKey K) :=
  rect (fiber (fine U v m h a t p q) i) (fiber (fine U v m h a t r s) j)

structure Stiff (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n))
    (σ : ∀ n, Law (ProdSeq X Y n)) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (t : ℝ)
    (p q : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) (k : WindowKey K) : Prop where
  left : ∀ i, 0 < mass U σ (Window U v m h p q r s k ∩ leftPart Y (fine U v m h k.1 t p q) i) →
    mass U ν (diffuse U ν v (-m) h (-k.1) t s k.2.2) ≤ 0
  right : ∀ i, 0 < mass U σ (Window U v m h p q r s k ∩ rightPart X (fine U v m h k.1 t r s) i) →
    mass U μ (diffuse U μ v (-m) h (-k.1) t q k.2.2) ≤ 0

theorem Stiff.pair {k : WindowKey K} (b : Stiff U μ ν σ v m h t p q r s k)
    (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (two : ∀ᶠ n in U.toFilter, ¬ (v n).inside 0 2)
    (lt : t < 1) (hH : Good U σ H) (hp : 0 < mass U σ H)
    (inc : H ⊆ Window U v m h p q r s k) :
    ∃ i j, 0 < mass U σ (H ∩ PairBox U v m h k.1 t p q r s i j) := by
  have e := inc.trans Set.inter_subset_left
  have lt' : t < 2 := by linarith only [lt]
  rcases diameter_fine dom hc free pos two lt hH hp e with ⟨i,_,g⟩ | ⟨j,_,g⟩
  · have n := b.left i (g.trans_le (mono U σ (Set.inter_subset_inter_left _ inc)))
    have x := hH.inter (leftPart_good dom hc (fine_good (p:=p) (q:=q) (a:=k.1) (m:=m)
      (t:=t) (v:=v) free pos) i)
    obtain ⟨j,w⟩ := right_full dom hc free pos lt' x g (Set.inter_subset_left.trans e)
      (fun _ u => congrArg Prod.snd (show states U v m h r s k.1 _ = k.2 from (inc u.1).2.2)) n
    refine ⟨i,j,?_⟩
    exact w.trans_le (mono U σ fun _ u => ⟨u.1.1,u.1.2,u.2⟩)
  · have n := b.right j (g.trans_le (mono U σ (Set.inter_subset_inter_left _ inc)))
    have x := hH.inter (rightPart_good dom hc (fine_good (p:=r) (q:=s) (a:=k.1) (m:=m)
      (t:=t) (v:=v) free pos) j)
    obtain ⟨i,w⟩ := left_full dom hc free pos lt' x g (Set.inter_subset_left.trans e)
      (fun _ u => congrArg Prod.snd (show states U v m h p q k.1 _ = k.2 from (inc u.1).2.1)) n
    refine ⟨i,j,?_⟩
    exact w.trans_le (mono U σ fun _ u => ⟨u.1.1,u.2,u.1.2⟩)

end
end Erdos104.Sandwich
/-! Common role-test interface. Each coordinate is tested separately.
All universal real-label tests follow from rational nonzero slope tests;
one may compose a role coordinate with the finite record projection. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X Y T : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {τ : ∀ n, Law (T n)}
    {F : ∀ n, T n → X n} {G : ∀ n, T n → Y n}
    {P : ∀ n, X n → K n} {R : ∀ n, Y n → K n} {W : ∀ n, T n → K n}

def compose (P : ∀ n, X n → K n) (F : ∀ n, T n → X n) : ∀ n, T n → K n :=
  fun n t => P n (F n t)

def records (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n)
    (B : Set (Space X)) (D : Set (Space Y)) :=
  lift F ⁻¹' B ∩ lift G ⁻¹' D

def Agrees (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n))
    (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (P : ∀ n, X n → K n) (R : ∀ n, Y n → K n) :=
  ∀ d a i, mass U μ (fiber (label U v m h d a P) i) =
    mass U ν (fiber (label U v m h d a R) i)

def Against (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n))
    (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n))
    (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (W : ∀ n, T n → K n) :=
  ∀ d a i, ∀ B D, Good U μ B → Good U ν D →
    Independent U τ (fiber (label U v m h d a W) i) (records F G B D)

def Versus (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n)) (ν : ∀ n, Law (Y n))
    (G : ∀ n, T n → Y n) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (W : ∀ n, T n → K n) :=
  ∀ d a i, ∀ D, Good U ν D →
    Independent U τ (fiber (label U v m h d a W) i) (lift G ⁻¹' D)

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] in
theorem Agrees.symm (g : Agrees U μ ν v m h P R) : Agrees U ν μ v m h R P :=
  fun d a i => (g d a i).symm

theorem Agrees.of_rational (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (test : ∀ (b : Space K) (r : ℚ), r ≠ 0 →
      Tendsto (fun n => (μ n).mass (atSlope v m h (centered P b) r n) -
        (ν n).mass (atSlope v m h (centered R b) r n)) U.toFilter (𝓝 0)) :
    Agrees U μ ν v m h P R := by
  intro d a i
  by_cases t : ∃ b, i = ball U v m h d a b
  · obtain ⟨b,rfl⟩ := t
    rw [fiber_label pos,fiber_label pos]
    exact cut_align free pos (test b) d a
  have u : fiber (label U v m h d a P) i = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x e => t ⟨lift P x,Eq.symm e⟩
  have w : fiber (label U v m h d a R) i = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x e => t ⟨lift R x,Eq.symm e⟩
  rw [u,w,empty,empty]

theorem Against.of_rational (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (pf : Preserves U τ μ F) (pg : Preserves U τ ν G)
    (test : ∀ (b : Space K) (r : ℚ), r ≠ 0 → ∀ (L : Code X) (M : Code Y),
      vanishing U τ (atSlope v m h (centered W b) r) (fun n t => L n (F n t) ∧ M n (G n t))) :
    Against U τ μ ν F G v m h W := by
  intro d a i B D b c
  rcases label_cases (v:=v) (m:=m) (d:=d) (a:=a) pos W i with e|⟨x,e⟩
  · rw [e]; simp [Independent,empty]
  rw [e]
  exact cut_rectangle free pos pf pg b c (test x) d a

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] [∀ n, Nonempty (T n)] in
theorem Against.one (g : Against U τ μ ν F G v m h W) : Versus U τ ν G v m h W := by
  intro d a i D k
  have e := g d a i Set.univ D (good_all U μ) k
  simpa only [records, Set.preimage_univ,Set.univ_inter] using e

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] [∀ n, Nonempty (T n)] in
theorem Against.swap (g : Against U τ μ ν F G v m h W) :
    Against U τ ν μ G F v m h W := by
  intro d a i D B b c
  simpa only [records,Set.inter_comm] using g d a i B D c b

theorem Agrees.project (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (pf : Preserves U τ μ F) : Agrees U τ μ v m h (compose P F) P :=
  fun _ _ _ => pf.mass_eq (good_fiber free pos _)

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] in
theorem records_good {B : Set (Space X)} {D : Set (Space Y)}
    (pf : Preserves U τ μ F) (pg : Preserves U τ ν G)
    (b : Good U μ B) (d : Good U ν D) :
    Good U τ (records F G B D) :=
  (pf.good b).inter (pg.good d)

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] in
theorem Against.compl (g : Against U τ μ ν F G v m h W)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (pf : Preserves U τ μ F) (pg : Preserves U τ ν G)
    (d : Side) (a : ℝ) (i : Set (Space K)) {B : Set (Space X)} {D : Set (Space Y)}
    (b : Good U μ B) (c : Good U ν D) :
    Independent U τ (fiber (label U v m h d a W) i)ᶜ (records F G B D) :=
  (Independent.complement (records_good pf pg b c) (good_fiber free pos _) (g d a i B D b c).symm).symm

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] in
theorem records_restrict {B : Set (Space X)} {D E : Set (Space Y)} :
    records F G B D ∩ lift G ⁻¹' E = records F G B (D ∩ E) := by
  rw [records,records,Set.preimage_inter,Set.inter_assoc]

end
end Erdos104.Sandwich
/-! From the actual three-role rectangle tests to both active endpoint
states inside every positive measurable subwindow. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X Y T Z : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {τ : ∀ n, Law (T n)}
    {π : ∀ n, Law (Z n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {F : ∀ n, T n → X n} {G : ∀ n, T n → Y n} {J : ∀ n, T n → Z n}
    {P Q : ∀ n, X n → K n} {R S : ∀ n, Y n → K n} {L M : ∀ n, Z n → K n}
    {a t C : ℝ} {x y : Space K}

structure Pitch (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n))
    (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n)) (π : ∀ n, Law (Z n))
    (F : ∀ n, T n → X n) (G : ∀ n, T n → Y n) (J : ∀ n, T n → Z n)
    (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (P Q : ∀ n, X n → K n) (R S : ∀ n, Y n → K n) (L M : ∀ n, Z n → K n) : Prop where
  pf : Preserves U τ μ F
  pg : Preserves U τ ν G
  fg : Coupled U τ μ ν F G
  jg : Coupled U τ π ν J G
  same : Agrees U μ ν v m h P R
  aligns : Agrees U τ ν v m h (compose L J) R
  xy : TwoDisks U ν v m (-m) h R S
  checkZ : Against U τ μ ν F G v m h (compose L J)
  checkW : Against U τ μ ν F G v (-m) h (compose M J)
  checkX : Versus U τ ν G v m h (compose P F)
  through : ∀ i, ∃ c d, Incident U (lift P (lift F i)) (lift Q (lift F i)) c d ∧
    Incident U (lift R (lift G i)) (lift S (lift G i)) c d ∧
    Incident U (lift L (lift J i)) (lift M (lift J i)) c d

def outlying (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a : ℝ) (x : Space K) (P : ∀ n, X n → K n) :=
  (fiber (label U v m h .closed a P) (ball U v m h .closed a x))ᶜ

variable (f : Pitch U τ μ ν π F G J v m h P Q R S L M)

include f in
theorem Pitch.strict (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (hp : 0 < mass U τ (records F G (around U v m h a x y P Q) (across U v m h a x y R S))) :
    mass U τ (insideClass U v m h a x (compose L J)) +
      mass U τ (outlying U v (-m) h (-a) y (compose M J)) < 1 := by
  have b := around_good (μ:=μ) (m:=m) (v:=v) (x:=x) (y:=y) (a:=a)
    (P:=P) (Q:=Q) free pos
  have d := across_good (ν:=ν) (m:=m) (v:=v) (x:=x) (y:=y) (a:=a)
    (R:=R) (S:=S) free pos
  apply Coarse.strict (P:=L) (Q:=M) (S:=S) (x:=x) (y:=y) (a:=a) (m:=m)
    (L:=label U v m h .strict a (compose L J)) free pos f.jg f.pg
    (records_good f.pf f.pg b d) hp (good_fiber free pos _).compl (fun _ => rfl)
    _ (good_fiber free pos) (f.aligns _ _)
  · exact f.checkW.compl free pos f.pf f.pg _ _ _ b d
  · intro i
    rw [records_restrict]
    exact f.checkW.compl free pos f.pf f.pg _ _ _ b (d.inter (good_fiber free pos _))
  · intro i j
    rw [records_restrict]
    exact f.checkZ _ _ _ _ _ b (d.inter (good_fiber free pos _))
  · exact fun _ u => u.2
  · intro i u
    obtain ⟨c,d,r,s,k⟩ := f.through i
    exact ⟨_,_,c,d,u.1.1,u.1.2,r,s,k⟩
  · exact fun _ u k => u ((ball_eq (d:=.closed) pos _ _).mpr k)

include f in
theorem Pitch.no_diffuse (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t)
    (hp : 0 < mass U τ (records F G (around U v m h a x y P Q) (across U v m h a x y R S)))
    (atom : 0 < mass U μ (insideClass U v m h (a+t) x P)) :
    mass U ν (diffuse U ν v (-m) h (-a) t S (ball U v (-m) h .closed (-a) y)) ≤ 0 := by
  have scene : Scene U v m h a x y P Q R S F G
      (insideClass U v m h a x (compose L J)) (outlying U v (-m) h (-a) y (compose M J)) := by
    intro i
    obtain ⟨c,d,e,g,k⟩ := f.through i
    refine ⟨_,_,c,d,e,g,k,?_,?_⟩
    · exact fun w l => w ((inside_class pos).mpr l)
    · exact fun w => (ball_eq (d:=.closed) pos _ _).mp (Classical.byContradiction w)
  have ag : Good U μ (insideClass U v m h (a+t) x P) := good_fiber free pos _
  have bg : Good U ν (suspect U ν v m h a t x y R S) :=
    (good_fiber free pos _).inter (diffuse_good free pos _)
  have r : 0 < mass U ν (insideClass U v m h (a+t) x R) :=
    atom.trans_eq (f.same _ _ _)
  exact scene.no_diffuse free pos nt f.fg f.pf f.pg (f.strict free pos hp)
    (good_fiber free pos _) (good_fiber free pos _).compl
    (f.checkZ _ _ _ _ _ ag bg) (f.checkW.compl free pos f.pf f.pg _ _ _ ag bg)
    (f.checkX _ _ _ _ bg) f.xy atom r

include f in
theorem Pitch.state (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t)
    (hp : 0 < mass U τ (records F G (around U v m h a x y P Q) (across U v m h a x y R S)))
    {i : Space X} (i₁ : x = lift P i) (i₂ : y = lift Q i)
    (atom : 0 < mass U μ (fiber (fine U v m h a t P Q) (fine U v m h a t P Q i))) :
    mass U ν (diffuse U ν v (-m) h (-a) t S (ball U v (-m) h .closed (-a) y)) ≤ 0 := by
  subst y
  apply f.no_diffuse free pos nt hp
  subst x
  exact atom.trans_le (mono U μ (fun _ j => congrArg Prod.fst
    (show fine U v m h a t P Q _ = fine U v m h a t P Q i from j)))

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem fine_closed (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    {i j : Space X} (e : fine U v m h a t P Q i = fine U v m h a t P Q j) :
    ball U v (-m) h .closed (-a) (lift Q j) = label U v (-m) h .closed (-a) Q i := by
  have l := fine_around pos nt e
  exact (ball_eq (d:=.closed) pos _ _).mpr ((l.2.swap pos).closed pos)

theorem records_transfer (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (pr : Preserves U τ σ (paired F G)) {B : Set (Space X)} {D : Set (Space Y)}
    (b : Good U μ B) (d : Good U ν D) :
    mass U τ (records F G B D) = mass U σ (rect B D) :=
  pr.mass_eq (dom.good hc (good_rect b d))

include f in
theorem Pitch.stiff (g : Pitch U τ ν μ π G F J v m h R S P Q L M)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (pr : Preserves U τ σ (paired F G)) (k : WindowKey K) :
    Stiff U μ ν σ v m h t P Q R S k := by
  constructor
  · intro i hp
    obtain ⟨u,e,p⟩ := anchor_left (P:=P) (Q:=Q) (R:=R) (S:=S) (m:=m) (a:=k.1)
      pos nt Set.inter_subset_left hp
    have atom := part_positive dom hc (fine_good free pos _) hp
    obtain ⟨z,j⟩ := Good.witness hp
    have ez : fine U v m h k.1 t P Q (lift (fst X Y) z) = fine U v m h k.1 t P Q u :=
      Eq.trans j.2 e.symm
    have ek : states U v m h P Q k.1 (lift (fst X Y) z) = k.2 := j.1.2.1
    have l : ball U v (-m) h .closed (-k.1) (lift Q u) = k.2.2 :=
      (fine_closed pos nt ez).trans (congrArg Prod.snd ek)
    rw [← l]
    apply f.state free pos nt _ (i:=u) rfl rfl
    · rwa [e]
    · rw [records_transfer dom hc pr (around_good free pos) (across_good free pos)]
      exact p
  · intro i hp
    obtain ⟨u,e,p⟩ := anchor_right (P:=P) (Q:=Q) (R:=R) (S:=S) (m:=m) (a:=k.1)
      pos nt Set.inter_subset_left hp
    have atom := part_positive' dom hc (fine_good free pos _) hp
    obtain ⟨z,j⟩ := Good.witness hp
    have ez : fine U v m h k.1 t R S (lift (snd X Y) z) = fine U v m h k.1 t R S u :=
      Eq.trans j.2 e.symm
    have ek : states U v m h R S k.1 (lift (snd X Y) z) = k.2 := j.1.2.2
    have l : ball U v (-m) h .closed (-k.1) (lift S u) = k.2.2 :=
      (fine_closed pos nt ez).trans (congrArg Prod.snd ek)
    rw [← l]
    apply g.state free pos nt _ (i:=u) rfl rfl
    · rwa [e]
    · have q := p.trans_eq (records_transfer dom hc pr (across_good free pos)
        (around_good free pos)).symm
      simpa only [records,Set.inter_comm] using q

include f in
theorem Pitch.active (g : Pitch U τ ν μ π G F J v m h R S P Q L M)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (two : ∀ᶠ n in U.toFilter, ¬ (v n).inside 0 2)
    (nt : 0 ≤ t) (lt : t < 1) (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (pr : Preserves U τ σ (paired F G)) {k : WindowKey K} {H : Set (Space (ProdSeq X Y))}
    (hH : Good U σ H) (hp : 0 < mass U σ H)
    (inc : H ⊆ Window U v m h P Q R S k) :
    ∃ i j, 0 < mass U σ (H ∩ PairBox U v m h k.1 t P Q R S i j) :=
  (f.stiff g free pos nt dom hc pr k).pair dom hc free pos two lt hH hp inc

end
end Erdos104.Sandwich
/-! K3: On the full Q cell a single R axis pays for both.
Two omitted-role tests are used on a rectangle, never on the
original near-four subevent. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {K X Y T Z : ℕ → Type} [∀ n, Field (K n)] {U : Ultrafilter ℕ}
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {τ : ∀ n, Law (T n)}
    {π : ∀ n, Law (Z n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {F : ∀ n, T n → X n} {G : ∀ n, T n → Y n} {J : ∀ n, T n → Z n}
    {P Q : ∀ n, X n → K n} {R S : ∀ n, Y n → K n} {L M : ∀ n, Z n → K n}
    {a t C : ℝ} {x y : Space K}

def patch (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a t : ℝ) (x y : Space K) (P Q : ∀ n, X n → K n) :=
  insideClass U v m h (a+t) x P ∩ insideClass U v (-m) h (-a+t) y Q

def broken (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (a t : ℝ) (x y : Space K) (R S : ∀ n, Y n → K n) :=
  insideClass U v m h (a+t) x R \ insideClass U v (-m) h (-a+t) y S

theorem patch_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Good U μ (patch U v m h a t x y P Q) :=
  (good_fiber free pos _).inter (good_fiber free pos _)

theorem broken_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n) :
    Good U ν (broken U v m h a t x y R S) :=
  (good_fiber free pos _).diff (good_fiber free pos _)

def Cheap (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n)) (v : ∀ n, LocalOrder (K n))
    (m h : ℕ → ℝ) (a : ℝ) (x y : Space K) (W V : ∀ n, T n → K n) :=
  mass U τ (insideClass U v m h a x W) + mass U τ (outlying U v (-m) h (-a) y V) < 1

variable (f : Pitch U τ μ ν π F G J v m h P Q R S L M)

include f in
theorem Pitch.broken_zero (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (cost : Cheap U τ v m h a x y (compose L J) (compose M J)) :
    mass U τ (records F G (patch U v m h a t x y P Q) (broken U v m h a t x y R S)) = 0 := by
  have pg := patch_good (U:=U) (v:=v) (m:=m) (a:=a) (t:=t) (x:=x) (y:=y)
    (P:=P) (Q:=Q) (μ:=μ) free pos
  have dg := broken_good (U:=U) (v:=v) (m:=m) (a:=a) (t:=t) (x:=x) (y:=y)
    (R:=R) (S:=S) (ν:=ν) free pos
  refine le_antisymm (le_of_not_gt fun b => ?_) (nn _ _ _)
  have k := must_remain cost (good_fiber free pos _) (good_fiber free pos _).compl
    (records_good f.pf f.pg pg dg) b (f.checkZ _ _ _ _ _ pg dg)
    (f.checkW.compl free pos f.pf f.pg _ _ _ pg dg)
  obtain ⟨i,⟨⟨p,q⟩,r,s⟩,no⟩ := Good.witness k
  obtain ⟨c,d,e,g,j⟩ := f.through i
  have w := (inside_class pos).mp q
  have z : ¬High U v m h a (lift L (lift J i)-x) :=
    fun u => no (Or.inl ((inside_class pos).mpr u))
  have u : ClosedCut U v (-m) h (-a) (lift M (lift J i)-y) :=
    (ball_eq (d:=.closed) pos _ _).mp (Classical.byContradiction fun k => no (Or.inr k))
  have l := force_geometry pos nt g e j ((inside_class pos).mp r) ((inside_class pos).mp p)
    ((w.closed pos).lower (le_add_of_nonneg_right nt)) z u
  exact s ((inside_class pos).mpr (l.trans w pos))

include f in
theorem Pitch.pay (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (cost : Cheap U τ v m h a x y (compose L J) (compose M J))
    (test : Versus U τ μ F v m h (compose R G)) :
    mass U τ (records F G (patch U v m h a t x y P Q) (patch U v m h a t x y R S)) =
    mass U μ (patch U v m h a t x y P Q) * mass U μ (insideClass U v m h (a+t) x P) := by
  let A := patch U v m h a t x y P Q
  let B := insideClass U v m h (a+t) x R
  let D := patch U v m h a t x y R S
  have ag : Good U μ A := patch_good free pos
  have bg : Good U ν B := good_fiber free pos _
  have dg : Good U ν D := patch_good free pos
  have g : records F G A D ⊆ records F G A B := fun _ k => ⟨k.1,k.2.1⟩
  have j : records F G A B \ records F G A D = records F G A (broken U v m h a t x y R S) := by
    ext i
    simp only [records,B,D,patch,broken,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_preimage]
    tauto
  have fee := f.broken_zero free pos nt cost
  rw [← j,(records_good f.pf f.pg ag bg).subtract (records_good f.pf f.pg ag dg) g] at fee
  have q : Independent U τ (lift G ⁻¹' B) (lift F ⁻¹' A) :=
    test _ _ _ _ ag
  have l : mass U τ (records F G A B) = mass U μ A * mass U μ (insideClass U v m h (a+t) x P) := by
    unfold records
    rw [q.symm,f.pf.mass_eq ag,f.pg.mass_eq bg]
    exact congrArg _ (f.same _ _ _).symm
  exact (sub_eq_zero.mp fee).symm.trans l

include f in
theorem Pitch.price (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (test : Versus U τ μ F v m h (compose R G)) {u w : Space K} :
    mass U τ (records F G (patch U v m h a t x y P Q) (patch U v m h a t u w R S)) ≤
    mass U μ (patch U v m h a t x y P Q) * mass U μ (insideClass U v m h (a+t) u P) := by
  let A := patch U v m h a t x y P Q
  let B := insideClass U v m h (a+t) u R
  have ag : Good U μ A := patch_good free pos
  have bg : Good U ν B := good_fiber free pos _
  have g : records F G A (patch U v m h a t u w R S) ⊆ records F G A B :=
    fun _ k => ⟨k.1,k.2.1⟩
  have q : Independent U τ (lift G ⁻¹' B) (lift F ⁻¹' A) := test _ _ _ _ ag
  apply (mono U τ g).trans_eq
  unfold records
  rw [q.symm,f.pf.mass_eq ag,f.pg.mass_eq bg]
  exact congrArg _ (f.same _ _ _).symm

include f in
theorem Pitch.exchange (dual : Pitch U τ μ ν π F G J v (-m) h Q P S R M L)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t)
    (cost : Cheap U τ v m h a x y (compose L J) (compose M J))
    (cost' : Cheap U τ v (-m) h (-a) y x (compose M J) (compose L J))
    (test : Versus U τ μ F v m h (compose R G))
    (test' : Versus U τ μ F v (-m) h (compose S G))
    (pr : TwoDisks U μ v m (-m) h P Q)
    (px : 0 < mass U μ (insideClass U v m h (a+t) x P))
    (py : 0 < mass U μ (insideClass U v (-m) h (-a+t) y Q)) :
    mass U μ (insideClass U v m h (a+t) x P) =
      mass U μ (insideClass U v (-m) h (-a+t) y Q) := by
  have ps : 0 < mass U μ (patch U v m h a t x y P Q) := by
    unfold patch insideClass
    rw [pr.classes free pos]
    exact mul_pos px py
  have left := f.pay free pos nt cost test
  have right := dual.pay free pos nt cost' test'
  apply mul_left_cancel₀ ps.ne'
  apply left.symm.trans
  simpa only [patch,neg_neg,Set.inter_comm] using right

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem same_patch_near (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {i : Space X} {j : Space Y} (u : i ∈ patch U v m h a t x y P Q)
    (w : j ∈ patch U v m h a t x y R S) :
    High U v 0 h (2*t) ((lift P i-lift R j)*(lift Q i-lift S j)) := by
  have e := ((inside_class pos).mp u.1).trans (((inside_class pos).mp w.1).swap pos) pos
  have l := ((inside_class pos).mp u.2).trans (((inside_class pos).mp w.2).swap pos) pos
  have k := e.scale (l.closed pos)
  rwa [add_neg_cancel,show a+t+(-a+t) = 2*t by ring] at k

end
end Erdos104.Sandwich
