import HeZhangSphere.Branch330FractionalCut
import HeZhangSphere.SixCovered
import HeZhangSphere.Branch600Closure
import HeZhangSphere.Branch411Seam

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem inward_nat_mono {f : Fin n → ℚ} {p : Fin n → ℕ}
    (cast : ∀ x, (p x : ℚ) = f x) (bin : Binary P f) :
    ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x := by
  intro x y xy black
  let e := undirected (dartOf G xy)
  have l : load P f e = f x - f y := by
    have wb := P.cross _ _ xy
    unfold load src dst
    rw [show e.val.val = edge x y from edge_pair _]
    unfold edge
    split <;> simp [black,wb]
  have le : f y ≤ f x := by rcases bin e with z|z <;> linarith
  rw [←cast,←cast] at le
  exact_mod_cast le

theorem inward_low_corner {f : Fin n → ℚ} (bands : InwardBands P r f) {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    {g : Face G} (hg : height P r (corner g) ≤ 6*k) : s g = s r := by
  by_cases eq : g = r
  · rw [eq]
  obtain ⟨v,vg,hv⟩ := lower_incident_center P r eq
  have old : level P r v < k := by unfold level; omega
  have bound : (level P r v : ℚ) < k := by exact_mod_cast old
  have low : f v < (k : ℚ) := by
    rcases bands.range P r v with h|h <;> unfold initial at h <;> linarith
  exact bands.low_shore P r cut _ low g vg

theorem pure_level_lower {f : Fin n → ℚ} (bands : InwardBands P r f) {p : Fin n → ℕ}
    (cast : ∀ x, (p x : ℚ) = f x) {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    {v : Fin n} (pure : Strict s (!s r) v) : k ≤ p v := by
  by_contra! lt
  obtain ⟨L⟩ := link_exists (G := G) v
  have q : f v < (k : ℚ) := by rw [←cast]; exact_mod_cast lt
  have eq := (bands.low_shore P r cut _ q (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
  cases z : s r <;> simp [z] at eq

private noncomputable def plateauBlacks (p : Fin n → ℕ) (s : Face G → Bool) (k : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => P.part v = false ∧ p v = k ∧ Strict s (!s r) v)

private theorem plateau_mass (p : Fin n → ℕ) {s : Face G → Bool} {k : ℕ}
    (mono : ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x)
    (cut : BoundaryAt s p k) (ge : ∀ v, Strict s (!s r) v → k ≤ p v) :
    let W := plateauWhites P p s (!s r) k
    let B := plateauBlacks P r p s k
    3*((W.card : ℤ) - B.card - charge P s (!s r)) =
      (boundaryLength (G := G) (highPart p s (!s r) k) : ℤ) := by
  classical
  let R := highPart p s (!s r) k
  let W := plateauWhites P p s (!s r) k
  let B := plateauBlacks P r p s k
  have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (hy : k+1 ≤ p y) : R y = true := by
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
    have sg := (of_decide_eq_true hx).2 g xg
    exact decide_eq_true ⟨hy,sg ▸ strict_off_level cut (by omega : p y ≠ k) yg⟩
  have mass := corrected_charge_of_order P p mono (k+1) R s (!s r) (fun _ h => (of_decide_eq_true h).1) closed
  have corr : correction P s (!s r) R = (B.card : ℤ) - W.card := by
    have bc : (B.card : ℤ) = ∑ v : Fin n, if v ∈ B then 1 else 0 := by simp [Finset.sum_boole]
    have wc : (W.card : ℤ) = ∑ v : Fin n, if v ∈ W then 1 else 0 := by simp [Finset.sum_boole]
    rw [bc,wc,←Finset.sum_sub_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro v _
    by_cases pure : Strict s (!s r) v
    · have le := ge v pure
      rcases eq_or_lt_of_le le with e|l
      · cases c : P.part v <;> simp [R,highPart,B,W,plateauBlacks,plateauWhites,spin,pure,←e,c]
      · cases c : P.part v <;> simp [R,highPart,B,W,plateauBlacks,plateauWhites,spin,pure,l,l.ne',c]
    · simp [R,highPart,B,W,plateauBlacks,plateauWhites,pure]
  rw [corr] at mass
  change 3*((W.card : ℤ) - B.card - charge P s (!s r)) = (boundaryLength (G := G) R : ℤ)
  omega

private theorem count_plateau (p : Fin n → ℕ) {s : Face G → Bool} {k : ℕ}
    (mono : ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x)
    (cut : BoundaryAt s p k) (ge : ∀ v, Strict s (!s r) v → k ≤ p v)
    (zero : charge P s (!s r) = 0) (six : boundaryLength (G := G) (highPart p s (!s r) k) = 6) :
    let W := plateauWhites P p s (!s r) k
    let B := plateauBlacks P r p s k
    W.card = B.card + 2 := by
  have mass := plateau_mass P r p mono cut ge
  dsimp only at mass ⊢
  rw [zero,six] at mass
  omega

/-- Strict black vertices at the omitted height of an inward repair. -/
noncomputable def inwardPlateauBlacks (p : Fin n → ℕ) (s : Face G → Bool) (k : ℕ) : Finset (Fin n) :=
  plateauBlacks P r p s k

/-- The strict white and black vertices of the omitted level give the
entire correction to the high part of an inward-repaired shore. -/
theorem inward_plateau_mass {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = f v) {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) :
    let W := plateauWhites P p s (!s r) k
    let B := inwardPlateauBlacks P r p s k
    3*((W.card : ℤ) - B.card - charge P s (!s r)) =
      (boundaryLength (G := G) (highPart p s (!s r) k) : ℤ) := by
  classical
  have bd : BoundaryAt s p k := fun e he =>
    ⟨by exact_mod_cast ((cast _).trans (cut e he).1),by exact_mod_cast ((cast _).trans (cut e he).2)⟩
  exact plateau_mass P r p (inward_nat_mono P cast bin) bd (fun _ => pure_level_lower P r bands cast cut)

/-- At equality in the six-edge estimate there are exactly two strict white
centres at the omitted height. One is an ordinary ear and the other the
white end of the only inward move at the next original band. No black
centre of the omitted height is strict on this side. -/
theorem six_inward_plateau {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = f v) {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (six : boundaryLength (G := G) (highPart p s (!s r) k) = 6)
    (ears : (Branch411.ordinaryEars P r s k).card ≤ 1)
    {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w) (lb : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0)) :
    ∃ v, v ∈ Branch411.ordinaryEars P r s k ∧ p v = k ∧
      Strict s (!s r) w ∧
      (∀ z, p z = k → (Strict s (!s r) z ↔ z = v ∨ z = w)) := by
  classical
  let W := plateauWhites P p s (!s r) k
  let B := plateauBlacks P r p s k
  let E := Branch411.ordinaryEars P r s k
  have bd : BoundaryAt s p k := fun e he =>
    ⟨by exact_mod_cast ((cast _).trans (cut e he).1), by exact_mod_cast ((cast _).trans (cut e he).2)⟩
  have mass := count_plateau P r p (inward_nat_mono P cast bin) bd
    (fun _ => pure_level_lower P r bands cast cut) zero six
  change W.card = B.card + 2 at mass
  have lw : level P r w = k+1 := mv.flat.symm.trans lb
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have wk : p w = k := by
    have z := (cast w).trans (values w lw)
    rw [initial,lw,if_neg bw.symm,if_pos rfl,sub_zero,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at z
    exact_mod_cast z
  have ordinary {v : Fin n} (white : P.part v = true) (pure : Strict s (!s r) v)
      (lv : level P r v = k) : v ∈ E := by
    unfold E Branch411.ordinaryEars
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨by simp,pure,lv.le,white⟩
    change ∀ g : Face G, v ∈ g.val → 6*k < height P r (corner g)
    intro g vg
    by_contra! le
    have bad := (inward_low_corner P r bands cut le).symm.trans (pure g vg)
    cases c : s r <;> simp [c] at bad
  have sub : W ⊆ insert w E := by
    intro v hv
    obtain ⟨white,atK,pure⟩ := (Finset.mem_filter.mp hv).2
    by_cases old : level P r v = k
    · exact Finset.mem_insert_of_mem (ordinary white pure old)
    have hot : level P r v = k+1 := by
      have fK := (cast v).symm.trans (show (p v : ℚ) = (k : ℚ) by rw [atK])
      rcases bands.range P r v with h|h
      · unfold initial at h
        have : level P r v = k := by exact_mod_cast h.symm.trans fK
        exact False.elim (old this)
      · have z : (level P r v : ℚ) = (k : ℚ)+1 := by unfold initial at h; linarith
        exact_mod_cast z
    have vb : v ≠ b := fun eq => by simp [eq,mv.start.black] at white
    apply Finset.mem_insert.mpr; left
    by_contra vw
    have z := (cast v).trans (values v hot)
    simp [atK,vb,vw,initial,hot] at z
  have limit := (Finset.card_le_card sub).trans (Finset.card_insert_le w E)
  have ec : E.card = 1 := by change E.card ≤ 1 at ears; omega
  have wc : W.card = 2 := by omega
  have bc : B = ∅ := Finset.card_eq_zero.mp (by omega)
  have wm : w ∉ E := by
    intro hm
    have le := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2.1
    omega
  have all : W = insert w E := by
    refine Finset.eq_of_subset_of_card_le sub ?_
    rw [Finset.card_insert_of_not_mem wm,ec,wc]
  obtain ⟨v,Eeq⟩ := Finset.card_eq_one.mp ec
  have vm : v ∈ W := by rw [all,Eeq]; simp
  have wm' : w ∈ W := by rw [all,Eeq]; simp
  have wp : Strict s (!s r) w := (Finset.mem_filter.mp wm').2.2.2
  refine ⟨v,by change v ∈ E; simp [Eeq],(Finset.mem_filter.mp vm).2.2.1,wp,?_⟩
  intro z zk
  constructor
  · intro pure
    cases color : P.part z
    · have bz : z ∈ B := Finset.mem_filter.mpr ⟨by simp,color,zk,pure⟩
      simp [bc] at bz
    · have zw : z ∈ W := Finset.mem_filter.mpr ⟨by simp,color,zk,pure⟩
      rw [all,Eeq] at zw
      simpa [or_comm] using zw
  · rintro (rfl|rfl)
    · exact (Finset.mem_filter.mp vm).2.2.2
    · exact wp

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.six_inward_plateau

#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_plateau_mass
