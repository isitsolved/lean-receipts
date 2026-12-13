import K0Mark104
/-! Actual projection witnesses. For each positive pair of fine cells,
obtain one point on an enlarged good rectangle, its center, the positive
costs, and the single-coordinate tests on that rectangle. -/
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


variable {k : WindowKey K} {i j i' j' : CellKey K}

structure Board (U : Ultrafilter ℕ) (τ : ∀ n, Law (T n))
    (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (t : ℝ)
    (P Q : ∀ n, X n → K n) (R S : ∀ n, Y n → K n) (W V : ∀ n, T n → K n)
    (k : WindowKey K) (i j : CellKey K) where
  x : Space X
  z : Space Y
  c : Space K
  d : Space K
  H : Set (Space T)
  xt : fine U v m h k.1 t P Q x = i
  zt : fine U v m h k.1 t R S z = j
  inside : states U v m h P Q k.1 x = k.2
  first : 0 < credit U τ v m h (k.1+t) W (lift P x)
  second : 0 < credit U τ v (-m) h (-k.1+t) V (lift Q x)
  mark : Mark U v m h k.1 t (lift P x) (lift Q x) (lift R z) (lift S z) c d
  site : Site U τ v m h k.1 t W V c d H

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem patch_same (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {i j : Space X} (b : i ∈ patch U v m h a t x y P Q)
    (d : j ∈ patch U v m h a t x y P Q) :
    High U v m h (a+t) (lift P i-lift P j) ∧
    High U v (-m) h (-a+t) (lift Q i-lift Q j) :=
  ⟨((inside_class pos).mp b.1).trans (((inside_class pos).mp d.1).swap pos) pos,
    ((inside_class pos).mp b.2).trans (((inside_class pos).mp d.2).swap pos) pos⟩

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem patch_inside (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t)
    {i j : Space X} (b : i ∈ patch U v m h a t (lift P j) (lift Q j) P Q) :
    states U v m h P Q a i = states U v m h P Q a j := by
  exact Prod.ext
    ((ball_eq (d:=.closed) pos _ _).mpr
      ((((inside_class pos).mp b.1).lower (le_add_of_nonneg_right nt)).closed pos))
    ((ball_eq (d:=.closed) pos _ _).mpr
      ((((inside_class pos).mp b.2).lower (le_add_of_nonneg_right nt)).closed pos))

omit [∀ n, Nonempty (Z n)] in
theorem Active.board (active : Active U σ v m h t P Q R S k i j)
    (f : Pitch U τ μ ν π F G J v m h P Q R S L M)
    (aw : Agrees U τ μ v (-m) h (compose M J) Q)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (triv : TrivialInts U v) (nt : 0 ≤ t) (lt : t < 1)
    (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (pr : Preserves U τ σ (paired F G)) :
    Nonempty (Board U τ v m h t P Q R S (compose L J) (compose M J) k i j) := by
  obtain ⟨b,g,u,r⟩ := active.realize
  obtain ⟨A,B,ag,bg,ab,loc,loc',near⟩ := active.box free pos lt dom hc u r
  have p := ab.trans_eq (records_transfer dom hc pr ag bg).symm
  let H := records F G A B
  have chord := coarse_hit (P:=P) (Q:=Q) (R:=R) (S:=S) (v:=v)
    (m:=m) (h:=h) (a:=k.1) (H:=Window U v m h P Q R S k) Set.inter_subset_left g
  have marks (i : Space T) (hi : i ∈ H) :
      ∃ c d, Mark U v m h k.1 t (lift P (lift F i)) (lift Q (lift F i))
        (lift R (lift G i)) (lift S (lift G i)) c d ∧
        Incident U (lift L (lift J i)) (lift M (lift J i)) c d := by
    obtain ⟨c,d,e,k,l⟩ := f.through i
    have x := loc hi.1
    have y := loc' hi.2
    refine ⟨c,d,⟨?_,?_,near _ hi.1 _ hi.2,e,k⟩,l⟩
    · exact unit_change pos nt chord.one ((inside_class pos).mp x.1) ((inside_class pos).mp y.1)
    · exact unit_change pos nt chord.two ((inside_class pos).mp x.2) ((inside_class pos).mp y.2)
  obtain ⟨i₀,m₀⟩ := Good.witness p
  obtain ⟨c,d,z,_⟩ := marks i₀ m₀
  let x := lift F i₀
  let y := lift G i₀
  have x₀ := loc m₀.1
  have e : fine U v m h k.1 t P Q x = fine U v m h k.1 t P Q (lift (fst X Y) b) :=
    by
      change x ∈ fiber (fine U v m h k.1 t P Q) (fine U v m h k.1 t P Q (lift (fst X Y) b))
      rw [fiber_patch]
      exact x₀
  have e' : fine U v m h k.1 t R S y = fine U v m h k.1 t R S (lift (snd X Y) b) :=
    by
      change y ∈ fiber (fine U v m h k.1 t R S) (fine U v m h k.1 t R S (lift (snd X Y) b))
      rw [fiber_patch]
      exact loc' m₀.2
  have ma : 0 < mass U μ A :=
    (p.trans_le (mono U τ Set.inter_subset_left)).trans_eq (f.pf.mass_eq ag)
  refine ⟨⟨x,y,c,d,H,e.trans u,e'.trans r,(patch_inside pos nt x₀).trans g.2.1,
    ?_,?_,z,⟨records_good f.pf f.pg ag bg,p,
      fun u => f.checkZ .strict (k.1+t) (ball U v m h .strict (k.1+t) u) A B ag bg,
      fun w => f.checkW .strict (-k.1+t) (ball U v (-m) h .strict (-k.1+t) w) A B ag bg,
      ?_⟩⟩⟩
  · unfold credit
    rw [f.aligns,← f.same]
    apply ma.trans_le
    apply mono U μ
    intro j l
    exact (ball_eq (d:=.strict) pos _ _).mpr (patch_same pos (loc l) x₀).1
  · unfold credit
    rw [aw]
    apply ma.trans_le
    apply mono U μ
    intro j l
    exact (ball_eq (d:=.strict) pos _ _).mpr (patch_same pos (loc l) x₀).2
  · intro j hj
    obtain ⟨q,w,z',r'⟩ := marks j hj
    have p₁ := patch_same pos (loc hj.1) x₀
    have p₂ := patch_same pos (loc' hj.2) (loc' m₀.2)
    exact ⟨q,w,z'.pin z pos triv p₁.1 p₂.1,z'.axes.pin z.axes pos triv p₁.2 p₂.2,r'⟩

variable {W V : ∀ n, T n → K n}

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem Board.project (b : Board U τ v m h t P Q R S W V k i j)
    (b' : Board U τ v m h t P Q R S W V k i' j')
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (triv : TrivialInts U v)
    (p : i.1 = i'.1) (q : j.1 = j'.1) : i.2 = i'.2 ∧ j.2 = j'.2 := by
  have l : label U v m h .strict (k.1+t) P b.x = label U v m h .strict (k.1+t) P b'.x :=
    (congrArg Prod.fst b.xt).trans (p.trans (congrArg Prod.fst b'.xt).symm)
  have r : label U v m h .strict (k.1+t) R b.z = label U v m h .strict (k.1+t) R b'.z :=
    (congrArg Prod.fst b.zt).trans (q.trans (congrArg Prod.fst b'.zt).symm)
  have d : label U v (-m) h .closed (-k.1) Q b.x = label U v (-m) h .closed (-k.1) Q b'.x :=
    congrArg Prod.snd (b.inside.trans b'.inside.symm)
  have z := b.mark.project b'.mark b.site b'.site free pos nt triv b.second
    ((ball_eq (d:=.closed) pos _ _).mp d) ((label_high pos).mp l) ((label_high pos).mp r)
  rw [← congrArg Prod.snd b.xt, ← congrArg Prod.snd b.zt,
    ← congrArg Prod.snd b'.xt, ← congrArg Prod.snd b'.zt]
  exact ⟨(ball_eq (d:=.strict) pos _ _).mpr z.1,(ball_eq (d:=.strict) pos _ _).mpr z.2⟩

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem Board.reverse (b : Board U τ v m h t P Q R S W V k i j)
    (b' : Board U τ v m h t P Q R S W V k i' j')
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (nt : 0 ≤ t) (triv : TrivialInts U v)
    (p : i.2 = i'.2) (q : j.2 = j'.2) : i.1 = i'.1 ∧ j.1 = j'.1 := by
  have l : label U v (-m) h .strict (-k.1+t) Q b.x = label U v (-m) h .strict (-k.1+t) Q b'.x :=
    (congrArg Prod.snd b.xt).trans (p.trans (congrArg Prod.snd b'.xt).symm)
  have r : label U v (-m) h .strict (-k.1+t) S b.z = label U v (-m) h .strict (-k.1+t) S b'.z :=
    (congrArg Prod.snd b.zt).trans (q.trans (congrArg Prod.snd b'.zt).symm)
  have d : label U v m h .closed k.1 P b.x = label U v m h .closed k.1 P b'.x :=
    congrArg Prod.fst (b.inside.trans b'.inside.symm)
  have z := b.mark.reverse b'.mark b.site b'.site free pos nt triv b.first
    ((ball_eq (d:=.closed) pos _ _).mp d) ((label_high pos).mp l) ((label_high pos).mp r)
  rw [← congrArg Prod.fst b.xt, ← congrArg Prod.fst b.zt,
    ← congrArg Prod.fst b'.xt, ← congrArg Prod.fst b'.zt]
  exact ⟨(ball_eq (d:=.strict) pos _ _).mpr z.1,(ball_eq (d:=.strict) pos _ _).mpr z.2⟩

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, Nonempty (T n)] in
theorem Board.separate (b : Board U τ v m h t P Q R S W V k i j)
    (pos : ∀ᶠ n in U.toFilter, 0 < h n) (nt : 0 ≤ t) :
    i.1 ≠ j.1 ∧ i.2 ≠ j.2 := by
  rw [← congrArg Prod.fst b.xt, ← congrArg Prod.fst b.zt,
    ← congrArg Prod.snd b.xt, ← congrArg Prod.snd b.zt]
  constructor
  · intro e
    have g : High U v m h (k.1+t) (lift P b.x-lift R b.z) :=
      (ball_eq (d:=.strict) pos _ _).mp e
    exact b.mark.fst.2 (g.lower (le_add_of_nonneg_right nt))
  · intro e
    have g : High U v (-m) h (-k.1+t) (lift Q b.x-lift S b.z) :=
      (ball_eq (d:=.strict) pos _ _).mp e
    exact b.mark.snd.2 (g.lower (le_add_of_nonneg_right nt))

end
end Erdos104.Sandwich
