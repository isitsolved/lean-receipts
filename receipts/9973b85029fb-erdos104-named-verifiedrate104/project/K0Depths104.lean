import K0Coordinates104
/-! Finite light-interval removal for independent ordered cuts.
Mass at threshold equalities is kept, not assumed zero. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Finset
open scoped Classical
noncomputable section

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {μ : ∀ n, Law (X n)} {U : Ultrafilter ℕ}
  {E F G : Set (Space X)}

theorem Independent.remove (f : Good U μ F) (g : Good U μ G) (e : Good U μ E)
    (s : G ⊆ F) (a : Independent U μ E F) (b : Independent U μ E G) :
    Independent U μ E (F \ G) := by
  have h : E ∩ (F \ G) = (E ∩ F) \ (E ∩ G) := by
    ext
    simp only [Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  unfold Independent
  rw [h,(e.inter f).subtract (e.inter g) (Set.inter_subset_inter Set.Subset.rfl s),
    f.subtract g s,a,b]
  ring

theorem Independent.complement (e : Good U μ E) (f : Good U μ F) (a : Independent U μ E F) :
    Independent U μ E Fᶜ := by
  have h : E ∩ Fᶜ = E \ (E ∩ F) := by
    ext
    simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_compl_iff]
    tauto
  unfold Independent
  rw [h,e.subtract (e.inter f) Set.inter_subset_left,f.complement,a]
  ring

structure Rays (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n))
    (A : ℝ → Set (Space X)) : Prop where
  anti : Antitone A
  good : ∀ s, Good U μ (A s)

def band {Z : Type} (A : ℝ → Set Z) (s : ℝ × ℝ) : Set Z := A s.1 \ A s.2
def overlap (i j : ℝ × ℝ) : ℝ × ℝ := (max i.1 j.1,min i.2 j.2)

variable {A B : ℝ → Set (Space X)}

theorem Rays.slice (a : Rays U μ A) (i : ℝ × ℝ) : Good U μ (band A i) :=
  (a.good _).diff (a.good _)

omit [∀ n, Nonempty (X n)] in
theorem Rays.overlap (a : Rays U μ A) (i j : ℝ × ℝ) :
    band A (overlap i j) = band A i ∩ band A j := by
  have f : A (max i.1 j.1) = A i.1 ∩ A j.1 := by
    rcases le_total i.1 j.1 with h|h
    · rw [max_eq_right h,Set.inter_eq_right.mpr (a.anti h)]
    · rw [max_eq_left h,Set.inter_eq_left.mpr (a.anti h)]
  have g : A (min i.2 j.2) = A i.2 ∪ A j.2 := by
    rcases le_total i.2 j.2 with h|h
    · rw [min_eq_left h,Set.union_eq_left.mpr (a.anti h)]
    · rw [min_eq_right h,Set.union_eq_right.mpr (a.anti h)]
  change A (max i.1 j.1) \ A (min i.2 j.2) = _
  rw [f,g]
  ext
  simp only [band,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff]
  tauto

theorem Rays.against (b : Rays U μ B) (e : Good U μ E)
    (h : ∀ r, Independent U μ E (B r)) (i : ℝ × ℝ) :
    Independent U μ E (band B i) := by
  rcases le_total i.1 i.2 with l|l
  · exact Independent.remove (b.good _) (b.good _) e (b.anti l) (h _) (h _)
  · have z : band B i = ∅ := Set.sdiff_eq_empty.mpr (b.anti l)
    simp [Independent,z,empty]

theorem Rays.pair (a : Rays U μ A) (b : Rays U μ B)
    (h : ∀ r s, Independent U μ (A r) (B s)) (i j : ℝ × ℝ) :
    Independent U μ (band A i) (band B j) := by
  apply b.against (a.slice i) _ j
  intro s
  exact (a.against (b.good s) (fun r => (h r s).symm) i).symm

def fresh {Z : Type} (B : ℝ → Set Z) (I : ℕ → ℝ × ℝ) (k : ℕ) (j : ℝ × ℝ) :=
  band B j \ head (fun n => band B (I n)) k

theorem Rays.fresh_good (b : Rays U μ B) (I : ℕ → ℝ × ℝ) (k : ℕ) (j : ℝ × ℝ) :
    Good U μ (fresh B I k j) :=
  (b.slice j).diff (good_head (fun n => b.slice (I n)) k)

theorem Rays.fresh_pair (a : Rays U μ A) (b : Rays U μ B)
    (h : ∀ r s, Independent U μ (A r) (B s)) (i : ℝ × ℝ)
    (I : ℕ → ℝ × ℝ) (k : ℕ) (j : ℝ × ℝ) :
    Independent U μ (band A i) (fresh B I k j) := by
  induction k generalizing j with
  | zero =>
    simpa only [fresh,head_zero,Set.sdiff_empty] using a.pair b h i j
  | succ k ih =>
    have e : fresh B I (k+1) j = fresh B I k j \ fresh B I k (Sandwich.overlap j (I k)) := by
      unfold fresh
      rw [head_succ,b.overlap]
      ext
      simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
      tauto
    have s : fresh B I k (Sandwich.overlap j (I k)) ⊆ fresh B I k j := by
      unfold fresh
      rw [b.overlap]
      exact fun _ t => ⟨t.1.1,t.2⟩
    rw [e]
    exact Independent.remove (b.fresh_good _ _ _) (b.fresh_good _ _ _) (a.slice i) s
      (ih _) (ih _)

def traps {Z : Type} (A B : ℝ → Set Z) (I : ℕ → ℝ × ℝ) (k : ℕ) :=
  band A (I k) ∩ fresh B I k (I k)

theorem Rays.light (a : Rays U μ A) (b : Rays U μ B)
    (h : ∀ r s, Independent U μ (A r) (B s)) (I : ℕ → ℝ × ℝ)
    {η : ℝ} (pos : 0 ≤ η) (small : ∀ n, mass U μ (band A (I n)) ≤ η)
    (free : U.toFilter ≤ atTop) :
    Good U μ (⋃ k, traps A B I k) ∧ mass U μ (⋃ k, traps A B I k) ≤ η := by
  have g (k) : Good U μ (traps A B I k) := (a.slice _).inter (b.fresh_good _ _ _)
  have m (k) : mass U μ (head (traps A B I) k) ≤ η * mass U μ (head (fun n => band B (I n)) k) := by
    induction k with
    | zero => simp [head_zero,empty]
    | succ k ih =>
      let D := head (fun n => band B (I n)) k
      have gd : Good U μ D := good_head (fun n => b.slice (I n)) _
      have f : D ∪ fresh B I k (I k) = D ∪ band B (I k) :=
        Set.union_sdiff_self
      have v := gd.add (b.fresh_good I k (I k)) (show Disjoint D (fresh B I k (I k)) from
        Set.disjoint_sdiff_right)
      rw [f] at v
      have t : mass U μ (traps A B I k) ≤ η * mass U μ (fresh B I k (I k)) := by
        rw [traps,a.fresh_pair b h]
        exact mul_le_mul_of_nonneg_right (small k) (nn _ _ _)
      rw [head_succ,head_succ,v,mul_add]
      exact ((good_head g k).subadd (g k)).trans (add_le_add ih t)
  exact ⟨good_iUnion free g,iUnion_le free g fun k =>
    (m k).trans (mul_le_of_le_one_right pos (cap _ _ _))⟩

theorem traps_cover {Z : Type} {A B : ℝ → Set Z} {x : Z}
    (eq : ∀ r, x ∈ A r ↔ x ∈ B r) {I : ℕ → ℝ × ℝ} (h : ∃ k, x ∈ band A (I k)) :
    x ∈ ⋃ k, traps A B I k := by
  have e (i : ℝ × ℝ) : x ∈ band A i ↔ x ∈ band B i := by
    simp only [band,Set.mem_sdiff,eq]
  let j := Nat.find h
  have m : x ∈ band A (I j) := Nat.find_spec h
  apply Set.mem_iUnion.mpr
  refine ⟨j,m,(e _).mp m,?_⟩
  rintro ⟨k,l,f⟩
  exact Nat.find_min h l ((e _).mpr f)

def point {Z : Type} (A : ℝ → Set Z) (r : ℝ) := {x | ∀ s, x ∈ A s ↔ s < r}
def RightOpen {Z : Type} (A : ℝ → Set Z) := ∀ r x, x ∈ A r → ∃ s, r < s ∧ x ∈ A s

theorem point_disjoint {Z : Type} (A : ℝ → Set Z) (a b : ℝ) (n : a ≠ b) :
    Disjoint (point A a) (point A b) := by
  rw [Set.disjoint_left]
  intro x ha hb
  have p : ∀ s, s < a ↔ s < b := fun s => (ha s).symm.trans (hb s)
  rcases n.lt_or_gt with t|t
  · exact (lt_irrefl a) ((p a).mpr t)
  · exact (lt_irrefl b) ((p b).mp t)

theorem Rays.thin (a : Rays U μ A) (free : U.toFilter ≤ atTop) (o : RightOpen A) (r : ℝ) :
    Good U μ (point A r) ∧ ∀ η : ℝ, mass U μ (point A r) < η →
      ∃ l s : ℚ, (l:ℝ) < r ∧ r < (s:ℝ) ∧ mass U μ (band A (l,s)) ≤ η := by
  obtain ⟨u,um,ul,ut⟩ := Real.exists_seq_rat_strictMono_tendsto r
  obtain ⟨v,vm,vl,vt⟩ := Real.exists_seq_rat_strictAnti_tendsto r
  let P := fun n => band A ((u n:ℝ),(v n:ℝ))
  have e : point A r = ⋂ n, P n := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro p n
      exact ⟨(p _).mpr (ul n),fun m => (vl n).not_ge ((p _).mp m).le⟩
    · intro p s
      constructor
      · intro h
        obtain ⟨i,k,hi⟩ := o _ _ h
        by_contra! n
        obtain ⟨j,l⟩ := (vt.eventually_lt_const (n.trans_lt k)).exists
        exact (p j).2 (a.anti l.le hi)
      · intro h
        obtain ⟨j,l⟩ := (ut.eventually_const_lt h).exists
        exact a.anti l.le (p j).1
  have mono : Antitone P := by
    intro j k n x p
    exact ⟨a.anti (Rat.cast_le.mpr (um.monotone n)) p.1,
      fun m => p.2 (a.anti (Rat.cast_le.mpr (vm.antitone n)) m)⟩
  have g (n) : Good U μ (P n) := a.slice _
  rw [e]
  refine ⟨good_iInter free g,?_⟩
  intro η pos
  obtain ⟨n,k⟩ := ((decreasing free g mono).eventually_lt_const pos).exists
  exact ⟨u n,v n,ul n,vl n,k.le⟩

/-- Given a light-atom cutoff, a countable list of light intervals
covers all matching points below that cutoff. -/
theorem Rays.rational_list (a : Rays U μ A) (free : U.toFilter ≤ atTop)
    (o : RightOpen A) {η : ℝ} (pos : 0 ≤ η) :
    ∃ I : ℕ → ℝ × ℝ, (∀ n, mass U μ (band A (I n)) ≤ η) ∧
      ∀ r, mass U μ (point A r) < η → ∀ x ∈ point A r, ∃ k, x ∈ band A (I k) := by
  obtain ⟨e,p⟩ := exists_surjective_nat (ℚ × ℚ)
  let q := fun n => (((e n).1:ℝ),((e n).2:ℝ))
  let I := fun n => if mass U μ (band A (q n)) ≤ η then q n else (0,0)
  refine ⟨I,?_,?_⟩
  · intro n
    unfold I
    split
    · assumption
    · simpa only [band,Set.sdiff_self,empty] using pos
  intro r m x h
  obtain ⟨l,s,u,v,t⟩ := (a.thin free o r).2 η m
  obtain ⟨n,k⟩ := p (l,s)
  have y : q n = ((l:ℝ),(s:ℝ)) := by simp [q,k]
  refine ⟨n,?_⟩
  rw [show I n = ((l:ℝ),(s:ℝ)) from by unfold I; rw [y,if_pos t]]
  exact ⟨(h _).mpr u,fun k => v.not_ge ((h _).mp k).le⟩

theorem Rays.atomic (a : Rays U μ A) (b : Rays U μ B)
    (h : ∀ r s, Independent U μ (A r) (B s))
    (free : U.toFilter ≤ atTop) (o : RightOpen A)
    {σ : ∀ n, Law (X n)} {C : ℝ} (dom : Dominates U σ μ C) (hc : 0 ≤ C)
    {η : ℝ} (pos : 0 < η) :
    ∃ T : Finset ℝ, (∀ r ∈ T, η/2 < mass U μ (point A r)) ∧
      ∀ H : Set (Space X), (∀ x ∈ H, ∃ r, x ∈ point A r ∧ x ∈ point B r) →
        mass U σ (H \ pieces (point A) T) ≤ C * η := by
  let c := large_finite (fun r => (a.thin free o r).1) (point_disjoint A) (half_pos pos)
  obtain ⟨I,m,p⟩ := a.rational_list free o pos.le
  have z := (a.light b h I pos.le m free).2
  refine ⟨c.toFinset,fun _ k => c.mem_toFinset.mp k,?_⟩
  intro H w
  apply (dom.mass_le hc _).trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_trans _ z
  apply mono
  rintro x ⟨hx,n⟩
  obtain ⟨r,e,f⟩ := w x hx
  have y : mass U μ (point A r) ≤ η/2 :=
    le_of_not_gt fun t => n ⟨r,c.mem_toFinset.mpr t,e⟩
  exact traps_cover (fun s => (e s).trans (f s).symm) (p r (y.trans_lt (half_lt_self pos)) x e)

end
end Erdos104.Sandwich
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet Finset
open scoped Classical
noncomputable section
variable {Z : Type}

def up (A : ℝ → Set Z) (r : ℝ) := cut .strict r A
def mirrored (B : ℝ → Set Z) (r : ℝ) := (cut .closed (-r) B)ᶜ

theorem up_open (A : ℝ → Set Z) : RightOpen (up A) := by
  rintro r x ⟨j,n,m⟩
  obtain ⟨s,l,t⟩ := exists_between n
  exact ⟨s,l,j,t,m⟩

theorem up_point (A : ℝ → Set Z) (g : Antitone A) (r : ℝ) :
    point (up A) r = cut .closed r A \ cut .strict r A := by
  ext x
  constructor
  · intro f
    refine ⟨?_,fun e => lt_irrefl _ ((f r).mp e)⟩
    intro s l
    obtain ⟨j,p,q⟩ := (f s).mpr l
    exact g p.le q
  · rintro ⟨h,k⟩ s
    constructor
    · rintro ⟨j,p,q⟩
      exact lt_of_not_ge fun l => k ⟨j,l.trans_lt p,q⟩
    · intro n
      obtain ⟨j,p,q⟩ := exists_between n
      exact ⟨j,p,h j q⟩

theorem mirrored_point (A : ℝ → Set Z) (g : Antitone A) (r : ℝ) :
    point (mirrored A) r = cut .closed (-r) A \ cut .strict (-r) A := by
  ext x
  constructor
  · intro f
    constructor
    · have k := not_not.mp (show ¬ ¬ x ∈ cut .closed (-r) A from
        fun v => lt_irrefl r ((f r).mp v))
      exact k
    · rintro ⟨j,p,q⟩
      have y := (f (-j)).mpr (by linarith only [p])
      apply y
      intro s t
      exact g (by linarith only [t] : s ≤ j) q
  · rintro ⟨h,k⟩ s
    constructor
    · intro n
      by_contra! l
      apply n
      intro t p
      exact h t (by linarith only [l,p])
    · intro l n
      obtain ⟨j,p,q⟩ := exists_between (neg_lt_neg l)
      exact k ⟨j,p,n j q⟩

variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] {U : Ultrafilter ℕ}
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)}

theorem Ready.up_rays {A : ℝ → Set (Space X)} (g : Ready U μ A)
    (free : U.toFilter ≤ atTop) : Rays U μ (up A) := by
  refine ⟨?_,fun _ => g.good free _ _⟩
  rintro i j k x ⟨m,n,w⟩
  exact ⟨m,k.trans_lt n,w⟩

theorem Ready.mirrored_rays {A : ℝ → Set (Space X)} (g : Ready U μ A)
    (free : U.toFilter ≤ atTop) : Rays U μ (mirrored A) := by
  refine ⟨?_,fun _ => (g.good free _ _).compl⟩
  intro i j l x n p
  exact n fun m k => p m (k.trans_le (neg_le_neg l))

variable {K : ℕ → Type} [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)}
    {p q : ∀ n, X n → K n} {r s : ∀ n, Y n → K n} {m m' h : ℕ → ℝ}

def atDepth (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (z : ∀ n, X n → K n) (a : ℝ) : Set (Space X) :=
  {x | Exact U v m h a (lift z x)}

theorem finite_depths (left : TwoDisks U μ v m m' h p q)
    (right : TwoDisks U ν v m m' h r s)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {σ : ∀ n, Law (ProdSeq X Y n)} {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C)
    (hc : 0 ≤ C) {η : ℝ} (hp : 0 < η) :
    ∃ T : Finset ℝ, (∀ a ∈ T, η/2 < mass U (pairLaw μ ν) (atDepth U v m h (delta p r) a)) ∧
      ∀ H : Set (Space (ProdSeq X Y)),
        (∀ x ∈ H, ∃ a, Exact U v m h a (lift (delta p r) x) ∧
          Exact U v m' h (-a) (lift (delta q s) x)) →
        mass U σ (H \ pieces (atDepth U v m h (delta p r)) T) ≤ C * η := by
  let A := profile U v m h (delta p r)
  let B := profile U v m' h (delta q s)
  have a : Ready U (pairLaw μ ν) A := ready_profile _ pos
  have b : Ready U (pairLaw μ ν) B := ready_profile _ pos
  have g (i j : ℝ) : Independent U (pairLaw μ ν) (up A i) (mirrored B j) :=
    Independent.complement (a.good free .strict _) (b.good free .closed _)
      (coordinate_match left right free pos _ _ _ _)
  have eq : point (up A) = atDepth U v m h (delta p r) := by
    funext i
    rw [up_point _ a.anti]
    rfl
  obtain ⟨T,t,z⟩ := (a.up_rays free).atomic (b.mirrored_rays free) g free
    (up_open A) dom hc hp
  rw [eq] at t z
  refine ⟨T,t,?_⟩
  intro H e
  apply z H
  intro x hx
  obtain ⟨i,j,k⟩ := e x hx
  exact ⟨i,j,by rw [mirrored_point _ b.anti]; exact k⟩

end
end Erdos104.Sandwich
/-! Passing from D4's finite tightness bound to finitely many real
orders carrying the true internal diameter event. -/

namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section

theorem length_unit {K : Type} [Field K] {v : LocalOrder K} {x y : K} {h : ℝ}
    (two : ¬v.inside 0 2) (pos : 0 < h) (near : v.inside (2*h) (x*y-4)) :
    x ≠ 0 ∧ y ≠ 0 ∧ v.ord x + v.ord y = 0 := by
  have t : ¬v.inside 0 4 := by
    simpa only [zero_add,show (2:K)*2=4 by ring] using K1.away_mul two two
  have r : v.inside 0 (x*y-4) := inside_mono (by positivity) near
  have f : ¬v.inside 0 (x*y) := by
    intro u
    have v := inside_sub u r
    rw [sub_sub_cancel] at v
    exact t v
  have n : x*y ≠ 0 := fun w => f (Or.inl w)
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp n
  have k : v.filter.high 0 2 := by
    simpa only [one_add_one_eq_two] using v.filter.add v.filter.one v.filter.one
  have l : v.filter.high 0 4 := by
    simpa only [zero_add,show (2:K)*2=4 by ring] using v.filter.mul k k
  have a := v.filter.add (show v.filter.high 0 (x*y-4) from r.imp_right le_of_lt) l
  rw [sub_add_cancel] at a
  have b : (v.ord (x*y):ℝ) = 0 :=
    le_antisymm (le_of_not_gt fun p => f (Or.inr p)) (a.resolve_left n)
  rw [v.mul nx ny] at b
  exact ⟨nx,ny,by exact_mod_cast b⟩

variable {U : Ultrafilter ℕ} {K : ℕ → Type} [∀ n, Field (K n)]
    {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ} {x y : Space K}

def normOrder (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (x : Space K) (n : ℕ) : ℝ :=
  ((v n).ord (x n) - m n)/h n

theorem exact_of_limit {a : ℝ} (p : ∀ᶠ n in U.toFilter, 0 < h n)
    (n : ∀ᶠ j in U.toFilter, x j ≠ 0)
    (t : Tendsto (normOrder v m h x) U.toFilter (𝓝 a)) : Exact U v m h a x := by
  constructor
  · intro s k
    filter_upwards [p,t.eventually_const_lt k] with j hj l
    right
    have b := (lt_div_iff₀ hj).mp l
    linarith only [b]
  · rintro ⟨s,k,e⟩
    obtain ⟨j,hj,nj,f,g⟩ := (p.and (n.and ((t.eventually_lt_const k).and e))).exists
    have b := (div_lt_iff₀ hj).mp f
    linarith only [b,g.resolve_left nj]

theorem opposite {R : ℝ} (p : ∀ᶠ n in U.toFilter, 0 < h n)
    (two : ∀ᶠ n in U.toFilter, ¬(v n).inside 0 2)
    (near : ∀ᶠ n in U.toFilter, (v n).inside (2*h n) (x n*y n-4))
    (tight : ∀ᶠ n in U.toFilter, |normOrder v m h x n| ≤ R) :
    ∃ a : ℝ, Exact U v m h a x ∧ Exact U v (fun n => -m n) h (-a) y := by
  have z : ∀ᶠ n in U.toFilter, x n ≠ 0 ∧ y n ≠ 0 ∧
      (v n).ord (x n) + (v n).ord (y n) = 0 :=
    (two.and (p.and near)).mono fun _ k => length_unit k.1 k.2.1 k.2.2
  have b : ((U.map (normOrder v m h x)) : Filter ℝ) ≤ 𝓟 (Set.Icc (-R) R) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact (show ∀ᶠ n in U.toFilter, normOrder v m h x n ∈ Set.Icc (-R) R from
      tight.mono fun _ f => abs_le.mp f)
  obtain ⟨a,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds _ b
  rw [Ultrafilter.coe_map] at k
  have t : Tendsto (normOrder v m h x) U.toFilter (𝓝 a) := k
  refine ⟨a,exact_of_limit p (z.mono fun _ g => g.1) t,
    exact_of_limit p (z.mono fun _ g => g.2.1) ?_⟩
  apply t.neg.congr'
  filter_upwards [z] with n f
  have e : ((v n).ord (x n):ℝ) + (v n).ord (y n) = 0 := by exact_mod_cast f.2.2
  unfold normOrder
  rw [← neg_div]
  congr 1
  linarith only [e]

variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {p q : ∀ n, X n → K n} {r s : ∀ n, Y n → K n}

def nearFour (v : ∀ n, LocalOrder (K n)) (h : ℕ → ℝ)
    (p q : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) : Code (ProdSeq X Y) :=
  fun n z => (v n).inside (2*h n) (delta p r n z * delta q s n z - 4)

def tailZ (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (p : ∀ n, X n → K n) (r : ∀ n, Y n → K n) (R : ℝ) : Code (ProdSeq X Y) :=
  fun n z => R < |(((v n).ord (delta p r n z):ℝ)-m n)/h n|

def Twin (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (p q : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) (a : ℝ) :=
  atDepth U v m h (delta p r) a ∩ atDepth U v (fun n => -m n) h (delta q s) (-a)

theorem twin_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (v : ∀ n, LocalOrder (K n)) (m : ℕ → ℝ) (σ : ∀ n, Law (ProdSeq X Y n))
    (p q : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) (a : ℝ) :
    Good U σ (Twin U v m h p q r s a) :=
  (good_exact σ pos v m _ free a).inter (good_exact σ pos v (fun n => -m n) _ free (-a))

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] in
theorem twin_disjoint (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (v : ∀ n, LocalOrder (K n)) (m : ℕ → ℝ) (σ : ∀ n, Law (ProdSeq X Y n))
    (p q : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) (a b : ℝ) (n : a ≠ b) :
    Disjoint (Twin U v m h p q r s a) (Twin U v m h p q r s b) := by
  have ne : Disjoint (atDepth U v m h (delta p r) a)
      (atDepth U v m h (delta p r) b) := by
    let A := profile U v m h (delta p r)
    have t := point_disjoint (up A) a b n
    have g : Antitone A := (ready_profile (v:=v) (m:=m) (z:=delta p r) σ pos).anti
    rw [up_point A g,up_point A g] at t
    exact t
  exact ne.mono Set.inter_subset_left Set.inter_subset_left

/-- A one-axis tail bound suffices. The numerical error loses one
tail fee and C times the independent light-interval fee. -/
theorem diameter_depths (left : TwoDisks U μ v m (fun n => -m n) h p q)
    (right : TwoDisks U ν v m (fun n => -m n) h r s)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (two : ∀ᶠ n in U.toFilter, ¬(v n).inside 0 2)
    {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 ≤ C)
    {η R : ℝ} (hp : 0 < η)
    (tail : ∀ᶠ n in U.toFilter, (σ n).mass (tailZ v m h p r R n) ≤ η) :
    ∃ T : Finset ℝ,
      (∀ a ∈ T, η/2 < mass U (pairLaw μ ν) (atDepth U v m h (delta p r) a)) ∧
      val U σ (nearFour v h p q r s) ≤
        (∑ a ∈ T, mass U σ (event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a)) +
        (C+1)*η := by
  let D := event U (nearFour v h p q r s)
  let Bad := event U (tailZ v m h p r R)
  let H := D \ Bad
  let F := Twin U v m h p q r s
  have gd : Good U σ D := good_internal _ _ _
  have gb : Good U σ Bad := good_internal _ _ _
  have gh := gd.diff gb
  have t : mass U σ Bad ≤ η := by
    unfold Bad
    rw [internal]
    exact le_of_tendsto (converges U σ _) tail
  have e (x : Space (ProdSeq X Y)) (hx : x ∈ H) : ∃ a, x ∈ F a := by
    have z : ∀ᶠ n in U.toFilter, |normOrder v m h (lift (delta p r) x) n| ≤ R :=
      (Ultrafilter.eventually_not.mpr hx.2).mono fun _ u => le_of_not_gt u
    exact opposite (y:=lift (delta q s) x) pos two hx.1 z
  obtain ⟨T,k,g⟩ := finite_depths left right free pos dom hc hp
  refine ⟨T,k,?_⟩
  have gx := g H e
  let B := fun a => D ∩ F a
  have good (a) : Good U σ (B a) := gd.inter (twin_good free pos v m σ p q r s a)
  have dis (a b) (ne : a ≠ b) : Disjoint (B a) (B b) :=
    (twin_disjoint pos v m σ p q r s a b ne).mono Set.inter_subset_right Set.inter_subset_right
  obtain ⟨b,y⟩ := disjoint_sum good dis T
  have z : H \ pieces B T ⊆ H \ pieces (atDepth U v m h (delta p r)) T := by
    rintro x ⟨hx,n⟩
    refine ⟨hx,?_⟩
    rintro ⟨a,ha,ka⟩
    obtain ⟨u,hx'⟩ := e x hx
    have l : a = u := by
      by_contra ne
      have anti := (ready_profile (v:=v) (m:=m) (z:=delta p r) σ pos).anti
      have d := point_disjoint (up (profile U v m h (delta p r))) a u ne
      rw [up_point _ anti,up_point _ anti] at d
      exact Set.disjoint_left.mp d ka hx'.1
    exact n ⟨a,ha,hx.1,l.symm ▸ hx'⟩
  have gh' : mass U σ H ≤ mass U σ (pieces B T) + C*η := by
    have s : H ⊆ pieces B T ∪ (H \ pieces B T) := by
      intro x hx
      by_cases w : x ∈ pieces B T
      · exact Or.inl w
      exact Or.inr ⟨hx,w⟩
    exact ((mono U σ s).trans (b.subadd (gh.diff b))).trans (add_le_add le_rfl
      ((mono U σ z).trans gx))
  have f : D ⊆ H ∪ Bad := by
    intro x hx
    by_cases w : x ∈ Bad
    · exact Or.inr w
    exact Or.inl ⟨hx,w⟩
  have l := ((mono U σ f).trans (gh.subadd gb)).trans (add_le_add gh' t)
  rw [y] at l
  rw [← internal]
  apply l.trans
  exact le_of_eq (by unfold B D F; ring)

end
end Erdos104.Sandwich
