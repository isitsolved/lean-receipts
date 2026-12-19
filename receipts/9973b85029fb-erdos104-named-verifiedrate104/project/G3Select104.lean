import G3Moving104

/-! Affine motions: pack any finite family of disjoint open bad intervals.
No atom is required to be dominated by Lebesgue measure; we refine the
partition anew at the finitely many jump endpoints for each chosen ℓ. -/

namespace Erdos104.Sampling.Sweep
open Finset
open scoped Classical
noncomputable section

abbrev Tile := ℝ × ℝ
def len (i : Tile) := i.2-i.1
def mid (i : Tile) := (i.1+i.2)/2
def within (i j : Tile) := j.1 ≤ i.1 ∧ i.2 ≤ j.2
def apart (i j : Tile) := i.2 ≤ j.1 ∨ j.2 ≤ i.1

structure Grid (L : Finset Tile) : Prop where
  pos : ∀ i ∈ L, i.1 < i.2
  sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → apart i j

def avoids (S : Finset ℝ) (i : Tile) := ∀ t ∈ S, t ≤ i.1 ∨ i.2 ≤ t

theorem Grid.smaller {L Z : Finset Tile} (G : Grid L) (h : Z ⊆ L) : Grid Z :=
  ⟨fun i hi => G.pos i (h hi),fun i hi j hj => G.sep i (h hi) j (h hj)⟩

theorem join {L Z : Finset Tile} (G : Grid L) (H : Grid Z)
    (h : ∀ i ∈ L, ∀ j ∈ Z, apart i j) :
    Grid (L ∪ Z) ∧ (∑ i ∈ L ∪ Z, len i) = (∑ i ∈ L, len i) + ∑ j ∈ Z, len j := by
  have hd : Disjoint L Z := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (G.pos i hi).not_ge ((h i hi i hj).elim id id)
  refine ⟨⟨fun i hi => (mem_union.mp hi).elim (G.pos i) (H.pos i),?_⟩,sum_union hd⟩
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact G.sep i hi j hj ne
  · exact h i hi j hj
  · exact (h j hj i hi).symm
  · exact H.sep i hi j hj ne

theorem one (S : Finset ℝ) (l r : ℝ) (lr : l < r) :
    ∃ L : Finset Tile, Grid L ∧ (∑ i ∈ L, len i) = r-l ∧
      ∀ i ∈ L, within i (l,r) ∧ avoids S i := by
  induction S using Finset.induction_on generalizing l r with
  | empty =>
    refine ⟨{(l,r)},⟨?_,?_⟩,?_,?_⟩
    · simpa using lr
    · simp
    · simp [len]
    · simp [within,avoids]
  | @insert x S _ ih =>
    by_cases q : l < x ∧ x < r
    · obtain ⟨L,G,e,h⟩ := ih l x q.1
      obtain ⟨Z,H,k,p⟩ := ih x r q.2
      obtain ⟨J,f⟩ := join G H (fun i hi j hj => Or.inl ((h i hi).1.2.trans (p j hj).1.1))
      refine ⟨_,J,?_,?_⟩
      · rw [f,e,k]; ring
      · intro i hi
        rcases mem_union.mp hi with hi|hi
        · obtain ⟨⟨u,v⟩,w⟩ := h i hi
          refine ⟨⟨u,v.trans q.2.le⟩,?_⟩
          intro t ht
          rcases mem_insert.mp ht with rfl|ht
          · exact Or.inr v
          · exact w t ht
        · obtain ⟨⟨u,v⟩,w⟩ := p i hi
          refine ⟨⟨q.1.le.trans u,v⟩,?_⟩
          intro t ht
          rcases mem_insert.mp ht with rfl|ht
          · exact Or.inl u
          · exact w t ht
    · obtain ⟨L,G,e,h⟩ := ih l r lr
      refine ⟨_,G,e,?_⟩
      intro i hi
      obtain ⟨⟨u,v⟩,w⟩ := h i hi
      refine ⟨⟨u,v⟩,?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact or_iff_not_imp_left.mpr fun hu =>
          v.trans (le_of_not_gt fun ht => q ⟨u.trans_lt (lt_of_not_ge hu),ht⟩)
      · exact w t ht

theorem refine_grid (S : Finset ℝ) {L : Finset Tile} (G : Grid L) :
    ∃ Z : Finset Tile, Grid Z ∧ (∑ j ∈ Z, len j) = ∑ i ∈ L, len i ∧
      ∀ j ∈ Z, (∃ i ∈ L, within j i) ∧ avoids S j := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,G,rfl,by simp⟩
  | @insert i L hi ih =>
    obtain ⟨Y,H,e,h⟩ := one S i.1 i.2 (G.pos i (mem_insert_self _ _))
    obtain ⟨Z,J,k,p⟩ := ih (G.smaller (subset_insert _ _))
    have dis : ∀ j ∈ Y, ∀ l ∈ Z, apart j l := by
      intro j hj l hl
      obtain ⟨u,hu,sub⟩ := (p l hl).1
      have hs := (h j hj).1
      rcases G.sep i (mem_insert_self _ _) u (mem_insert_of_mem hu) (fun eq => hi (eq ▸ hu)) with a|a
      · exact Or.inl (hs.2.trans (a.trans sub.1))
      · exact Or.inr (sub.2.trans (a.trans hs.1))
    obtain ⟨F,E⟩ := join H J dis
    refine ⟨_,F,?_,?_⟩
    · rw [E,e,k,sum_insert hi]; rfl
    · intro j hj
      rcases mem_union.mp hj with hj|hj
      · exact ⟨⟨i,mem_insert_self _ _,(h j hj).1⟩,(h j hj).2⟩
      · obtain ⟨⟨u,hu,a⟩,b⟩ := p j hj
        exact ⟨⟨u,mem_insert_of_mem hu,a⟩,b⟩

theorem pack {L : Finset Tile} (G : Grid L) (l r : ℝ) (lr : l ≤ r)
    (sub : ∀ i ∈ L, l ≤ i.1 ∧ i.2 ≤ r) :
    (∑ i ∈ L, len i) ≤ r-l := by
  induction L using Finset.strongInductionOn generalizing l with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty]
      exact sub_nonneg.mpr lr
    obtain ⟨i,hi,hm⟩ := exists_min_image L Prod.fst hne
    have hs : ∀ j ∈ L.erase i, i.2 ≤ j.1 ∧ j.2 ≤ r := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact ⟨(G.sep i hi j hj ne.symm).resolve_right
        (not_le.mpr ((hm j hj).trans_lt (G.pos j hj))),(sub j hj).2⟩
    have a := ih _ (erase_ssubset hi) (G.smaller (erase_subset _ _))
      i.2 (sub i hi).2 hs
    rw [← sum_erase_add _ _ hi,len]
    linarith only [a,(sub i hi).1]

def lo (a b q ℓ : ℝ) := min ((q-b)/a) ((q+ℓ-b)/a)
def hi (a b q ℓ : ℝ) := max ((q-b)/a) ((q+ℓ-b)/a)

theorem span {a b q ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    hi a b q ℓ - lo a b q ℓ = ℓ / |a| := by
  unfold hi lo
  rw [max_sub_min_eq_abs,← sub_div,abs_div]
  rw [show q+ℓ-b-(q-b) = ℓ by ring,abs_of_nonneg hℓ]

theorem enclose {a b q ℓ s : ℝ} (ha : a ≠ 0) (h : q ≤ a*s+b ∧ a*s+b < q+ℓ) :
    lo a b q ℓ ≤ s ∧ s ≤ hi a b q ℓ := by
  unfold lo hi
  rcases ha.lt_or_gt with h'|h'
  · exact ⟨min_le_of_right_le ((div_le_iff_of_neg h').mpr (by linarith only [h.2])),
      le_max_of_le_left ((le_div_iff_of_neg h').mpr (by linarith only [h.1]))⟩
  · exact ⟨min_le_of_left_le ((div_le_iff₀ h').mpr (by linarith only [h.1])),
      le_max_of_le_right ((le_div_iff₀ h').mpr (by linarith only [h.2]))⟩

theorem mid_bound {i : Tile} (h : i.1 < i.2) : i.1 < mid i ∧ mid i < i.2 := by
  unfold mid
  constructor <;> linarith only [h]

def fence (Q : Finset ℝ) (a b ℓ : ℝ) : Finset ℝ :=
  (Q.image (fun q => lo a b q ℓ)) ∪ Q.image (fun q => hi a b q ℓ)

theorem distribute {L : Finset Tile} (G : Grid L) {a b ℓ : ℝ} (ha : a ≠ 0) (hℓ : 0 ≤ ℓ)
    (Q : Finset ℝ) (sub : ∀ i ∈ L, avoids (fence Q a b ℓ) i) (q : ℝ) (hq : q ∈ Q) :
    (∑ i ∈ L, if q ≤ a * mid i + b ∧ a * mid i + b < q+ℓ then len i else 0) ≤ ℓ / |a| := by
  rw [← sum_filter,← span (b:=b) (q:=q) hℓ]
  apply pack (G.smaller (filter_subset _ _)) _ _ min_le_max
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  have hm := mid_bound (G.pos i hi)
  have en := enclose ha h
  have l := sub i hi (lo a b q ℓ) (mem_union.mpr (Or.inl (mem_image.mpr ⟨q,hq,rfl⟩)))
  have r := sub i hi (Sweep.hi a b q ℓ) (mem_union.mpr (Or.inr (mem_image.mpr ⟨q,hq,rfl⟩)))
  exact ⟨l.resolve_right (not_le.mpr (en.1.trans_lt hm.2)),
    r.resolve_left (not_le.mpr (hm.1.trans_le en.2))⟩

open Erdos104.OrderDet

variable {K X : Type} [Field K] [Fintype X]

def jumpsAt (v : LocalOrder K) (f : X → K) : Finset ℝ :=
  (univ : Finset (X × X)).image fun p => (v.ord (f p.1-f p.2):ℝ)

theorem spread_grid {L : Finset Tile} (G : Grid L) {a b ℓ : ℝ} (ha : a ≠ 0) (hℓ : 0 ≤ ℓ)
    (v : LocalOrder K) (f : X → K)
    (sub : ∀ i ∈ L, avoids (fence (jumpsAt v f) a b ℓ) i) :
    Spread L len (fun i => a*mid i+b) v f ℓ (ℓ/|a|) :=
  fun i j _ => distribute G ha hℓ _ sub _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)

theorem packing_aux (μ : Law X) (v : LocalOrder K) (f g : X → K)
    {a b d e δ : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (pos : 0 < δ)
    (bd : BddAbove (lengths μ (δ/2) v f g))
    {L : Finset Tile} (G : Grid L)
    (bad : ∀ i ∈ L, ∀ s, i.1 < s → s < i.2 →
      atypical μ v f g (a*s+b) (d*s+e) δ)
    {ℓ : ℝ} (hs : width μ (δ/2) v f g < ℓ) :
    δ^2 * (∑ i ∈ L, len i) ≤ 5*(ℓ/|a| + ℓ/|d|) := by
  have h0 : 0 ≤ width μ (δ/2) v f g :=
    le_csSup bd (show 0 ∈ lengths μ (δ/2) v f g from Or.inl rfl)
  have hℓ := (h0.trans hs.le)
  let S := fence (jumpsAt v f) a b ℓ
  let T := fence (jumpsAt v g) d e ℓ
  obtain ⟨Z,H,eq,sub⟩ := refine_grid (S ∪ T) G
  have bar : ∀ i ∈ Z, atypical μ v f g (a*mid i+b) (d*mid i+e) δ := by
    intro i hi
    obtain ⟨j,hj,s⟩ := (sub i hi).1
    have h := mid_bound (H.pos i hi)
    exact bad j hj _ (s.1.trans_lt h.1) (h.2.trans_le s.2)
  have hz : ∀ i ∈ Z, 0 ≤ len i := fun i hi => sub_nonneg.mpr (H.pos i hi).le
  have h1 : ∀ i ∈ Z, avoids S i :=
    fun i hi x hx => (sub i hi).2 x (mem_union_left _ hx)
  have h2 : ∀ i ∈ Z, avoids T i :=
    fun i hi x hx => (sub i hi).2 x (mem_union_right _ hx)
  have h := moving μ v f g Z len (fun i => a*mid i+b) (fun i => d*mid i+e) hz
    pos bd hs (by positivity : 0 ≤ ℓ/|a|) (by positivity : 0 ≤ ℓ/|d|)
    (spread_grid H ha hℓ v f h1) (spread_grid H hd hℓ v g h2)
  have num : badTotal μ v f g Z len (fun i => a*mid i+b) (fun i => d*mid i+e) δ =
      ∑ i ∈ L, len i := by
    rw [← eq,badTotal]
    exact sum_congr rfl fun i hi => if_pos (bar i hi)
  rwa [num] at h

/-- Disjoint affine test intervals. The packing endpoint is the actual
width supremum: no residual ℓ-width or number-of-places error. -/
theorem packing (μ : Law X) (v : LocalOrder K) (f g : X → K)
    {a b d e δ : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (pos : 0 < δ)
    (bd : BddAbove (lengths μ (δ/2) v f g))
    {L : Finset Tile} (G : Grid L)
    (bad : ∀ i ∈ L, ∀ s, i.1 < s → s < i.2 →
      atypical μ v f g (a*s+b) (d*s+e) δ) :
    δ^2 * (∑ i ∈ L, len i) ≤
      5*(1/|a| + 1/|d|) * width μ (δ/2) v f g := by
  let C := 5*(1/|a| + 1/|d|)
  have hc : 0 < C := by unfold C; positivity
  let w := width μ (δ/2) v f g
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs : w < w+ε/C := lt_add_of_pos_right _ (div_pos hε hc)
  apply le_trans (packing_aux μ v f g ha hd pos bd G bad hs)
  change 5*((w+ε/C)/|a| + (w+ε/C)/|d|) ≤ C*w+ε
  calc
    _ = C*(w+ε/C) := by unfold C; ring
    _ ≤ _ := by rw [mul_add,mul_div_cancel₀ _ hc.ne']

end
end Erdos104.Sampling.Sweep

/-! Finite affine test selection. Nonempty disks can be recentered at an
actual sample label. Thus there are finitely many breakpoints for the
existential choice of both centers, not merely for one fixed center. -/

namespace Erdos104.Sampling.Sweep
open Finset Erdos104.OrderDet
open scoped Classical
noncomputable section

def free (i : Tile) (s : ℝ) := i.1 < s ∧ s < i.2

/-- A test is constant on any open interval avoiding its finite exceptional
coordinates, with a budget for disjoint bad intervals. Its values at the
exceptional coordinates do not matter for the selection principle. -/
structure Calibrated (P : ℝ → Prop) (B : ℝ) : Prop where
  stable : ∃ S : Finset ℝ, ∀ i, avoids S i → ∀ s t, free i s → free i t → P s → P t
  budget : ∀ L, Grid L → (∀ i ∈ L, ∀ s, free i s → P s) → ∑ i ∈ L, len i ≤ B

variable {K X : Type} [Field K] [Fintype X]

def cuts (v : LocalOrder K) (f : X → K) (a b : ℝ) :=
  (jumpsAt v f).image fun q => (q-b)/a

theorem disk_move (v : LocalOrder K) (f : X → K) (i : Tile)
    {a b : ℝ} (ha : a ≠ 0) (h : avoids (cuts v f a b) i)
    {s t : ℝ} (hs : free i s) (ht : free i t) (j k : X) :
    v.inside (a*s+b) (f j-f k) → v.inside (a*t+b) (f j-f k) := by
  intro hx
  rcases hx with e|h'
  · exact Or.inl e
  right
  let q := (v.ord (f j-f k):ℝ)
  have m : (q-b)/a ∈ cuts v f a b :=
    mem_image.mpr ⟨q,mem_image.mpr ⟨(j,k),mem_univ _,rfl⟩,rfl⟩
  change a*s+b < q at h'
  change a*t+b < q
  rcases ha.lt_or_gt with hn|hp
  · have l : (q-b)/a < s := (div_lt_iff_of_neg hn).mpr (by linarith only [h'])
    have e := (h _ m).resolve_right (not_le.mpr (l.trans hs.2))
    have x := (div_lt_iff_of_neg hn).mp (e.trans_lt ht.1)
    linarith only [x]
  · have l : s < (q-b)/a := (lt_div_iff₀ hp).mpr (by linarith only [h'])
    have e := (h _ m).resolve_left (not_le.mpr (hs.1.trans l))
    have x := (lt_div_iff₀ hp).mp (ht.2.trans_le e)
    linarith only [x]

omit [Fintype X] in
theorem recenter (v : LocalOrder K) (f : X → K) (s : ℝ) (a : K) (k : X)
    (hk : v.inside s (f k-a)) (j : X) :
    v.inside s (f j-a) ↔ v.inside s (f j-f k) := by
  constructor
  · intro h
    simpa only [sub_sub_sub_cancel_right] using inside_sub h hk
  · intro h
    simpa only [sub_add_sub_cancel] using inside_add h hk

theorem inhabited_disk (μ : Law X) (A : X → Prop) (pos : 0 < μ.mass A) :
    ∃ i, A i := by
  by_contra! h
  simp [Law.mass,h] at pos

theorem recentered (μ : Law X) (v : LocalOrder K) (f : X → K) (i : Tile)
    {a b : ℝ} (ha : a ≠ 0) (h : avoids (cuts v f a b) i)
    {s t : ℝ} (hs : free i s) (ht : free i t) (z : K)
    (hz : 0 < μ.mass (disk v (fun j => f j-z) (a*s+b))) :
    ∃ k, disk v (fun j => f j-z) (a*s+b) = disk v (fun j => f j-f k) (a*t+b) := by
  obtain ⟨k,hk⟩ := inhabited_disk μ _ hz
  refine ⟨k,?_⟩
  funext j
  apply propext
  exact (recenter v f _ z k hk j).trans
    ⟨disk_move v f i ha h hs ht j k,disk_move v f i ha h ht hs j k⟩

theorem calibrated (μ : Law X) (v : LocalOrder K) (f g : X → K)
    {a b d e δ : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (pos : 0 < δ)
    (bd : BddAbove (lengths μ (δ/2) v f g)) :
    Calibrated (fun s => atypical μ v f g (a*s+b) (d*s+e) δ)
      (5*(1/|a|+1/|d|)*width μ (δ/2) v f g / δ^2) := by
  constructor
  · refine ⟨cuts v f a b ∪ cuts v g d e,?_⟩
    rintro i hi s t hs ht ⟨x,y,h⟩
    let A := disk v (fun j => f j-x) (a*s+b)
    let B := disk v (fun j => g j-y) (d*s+e)
    change δ < |μ.mass (fun j => A j ∧ B j)-μ.mass A*μ.mass B| at h
    obtain ⟨hx,hy⟩ := μ.heavy h
    have hf : avoids (cuts v f a b) i := fun _ u => hi _ (mem_union_left _ u)
    have hg : avoids (cuts v g d e) i := fun _ u => hi _ (mem_union_right _ u)
    obtain ⟨j,eq⟩ := recentered μ v f i ha hf hs ht x (pos.trans hx)
    obtain ⟨k,ek⟩ := recentered μ v g i hd hg hs ht y (pos.trans hy)
    refine ⟨f j,g k,?_⟩
    unfold A B at h
    rwa [eq,ek] at h
  · intro L G bad
    rw [le_div_iff₀ (pow_pos pos 2),mul_comm]
    exact packing μ v f g ha hd pos bd G (fun i hi s x y => bad i hi s ⟨x,y⟩)

/-- Avoid any finite list of boundary points while selecting an interior
value. One finite family can merge unrelated affine tests at different
slopes, and the centers can be selected adversarially afterwards. -/
theorem avoid_finite {L : Finset Tile} (G : Grid L)
    {P : ℝ → Prop} {B : ℝ} (h : Calibrated P B)
    (room : B < ∑ i ∈ L, len i) (E : Finset ℝ) :
    ∃ i ∈ L, ∃ s, free i s ∧ s ∉ E ∧ ¬ P s := by
  by_contra! no
  obtain ⟨Z,J,eq,hz⟩ := refine_grid E G
  have cap := h.budget Z J (by
    intro j hj s hs
    obtain ⟨⟨i,hi,sub⟩,av⟩ := hz j hj
    refine no i hi s ⟨sub.1.trans_lt hs.1,hs.2.trans_le sub.2⟩ ?_
    intro e
    exact (av s e).elim hs.1.not_ge hs.2.not_ge)
  exact room.not_ge (eq ▸ cap)

theorem Calibrated.combine {J : Type} (T : Finset J)
    (P : J → ℝ → Prop) (B : J → ℝ) (ok : ∀ j ∈ T, Calibrated (P j) (B j)) :
    Calibrated (fun s => ∃ j ∈ T, P j s) (∑ j ∈ T, B j) := by
  have hs : ∀ j, ∃ S : Finset ℝ, j ∈ T → ∀ i, avoids S i →
      ∀ s t, free i s → free i t → P j s → P j t := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨S,a⟩ := (ok j hj).stable
      exact ⟨S,fun _ => a⟩
    · exact ⟨∅,fun u => (hj u).elim⟩
  choose S hS using hs
  let Z := T.biUnion S
  have sub {i : Tile} (a : avoids Z i) (j : J) (hj : j ∈ T) : avoids (S j) i :=
    fun _ h => a _ (mem_biUnion.mpr ⟨j,hj,h⟩)
  constructor
  · refine ⟨Z,?_⟩
    rintro i hi s t x y ⟨j,hj,h⟩
    exact ⟨j,hj,hS j hj i (sub hi j hj) s t x y h⟩
  · intro L G bad
    obtain ⟨Y,H,eq,hy⟩ := refine_grid Z G
    have bytest : ∀ j ∈ T, (∑ i ∈ Y, if P j (mid i) then len i else 0) ≤ B j := by
      intro j hj
      rw [← sum_filter]
      apply (ok j hj).budget _ (H.smaller (filter_subset _ _))
      intro i hi s u
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact hS j hj i (sub (hy i hi).2 j hj) _ _ (mid_bound (H.pos i hi)) u h
    rw [← eq]
    apply le_trans _ (sum_le_sum bytest)
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    obtain ⟨l,hl,within'⟩ := (hy i hi).1
    have h := mid_bound (H.pos i hi)
    obtain ⟨j,hj,hp⟩ := bad l hl (mid i)
      ⟨within'.1.trans_lt h.1,h.2.trans_le within'.2⟩
    have nn (k : J) (_ : k ∈ T) : (0:ℝ) ≤ if P k (mid i) then len i else 0 := by
      split
      · exact sub_nonneg.mpr (H.pos i hi).le
      · exact le_rfl
    simpa only [if_pos hp] using single_le_sum nn hj

theorem choose_at_place {J P : Type} (S : Finset P) (T : Finset J)
    (L : P → Finset Tile) (grid : ∀ p ∈ S, Grid (L p))
    (test : P → J → ℝ → Prop) (B : P → J → ℝ)
    (ok : ∀ p ∈ S, ∀ j ∈ T, Calibrated (test p j) (B p j))
    (room : (∑ p ∈ S, ∑ j ∈ T, B p j) < ∑ p ∈ S, ∑ i ∈ L p, len i)
    (E : P → Finset ℝ) :
    ∃ p ∈ S, ∃ i ∈ L p, ∃ s, free i s ∧ s ∉ E p ∧ ∀ j ∈ T, ¬ test p j s := by
  obtain ⟨p,hp,h⟩ := exists_lt_of_sum_lt room
  obtain ⟨i,hi,s,a,b,c⟩ := avoid_finite (grid p hp)
    (Calibrated.combine T (test p) (B p) (ok p hp)) h (E p)
  exact ⟨p,hp,i,hi,s,a,b,fun j hj e => c ⟨j,hj,e⟩⟩

end
end Erdos104.Sampling.Sweep
