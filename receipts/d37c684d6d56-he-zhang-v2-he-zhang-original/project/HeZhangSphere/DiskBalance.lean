import HeZhangSphere.CutBudget

namespace HeZhang.FacialMap.Sphere
open scoped BigOperators
open Site
variable {n : Nat} {G : Map n}

def spin (P : Bipartition G) (x : Fin n) : ℤ := if P.part x then -1 else 1

/-- A signed vertex count multiplied by three equals the signed outgoing
boundary count. Each interior primal edge cancels with its reverse. -/
theorem three_times_mass (P : Bipartition G) (region : Fin n → Bool) :
    3 * (∑ x : Fin n, if region x then spin P x else 0) =
    ∑ d : Dart G, if region d.val.1 && !region d.val.2 then spin P d.val.1 else 0 := by
  classical
  let w (x : Fin n) := if region x then spin P x else 0
  have repeated : (∑ d : Dart G, w d.val.1) = 3 * ∑ x, w x := by
    rw [Finset.sum_coe_sort (G.faces.flatMap darts).toFinset (fun d : Fin n × Fin n => w d.1),List.sum_toFinset _ (darts_nodup G),
      (G.embedding.map (fun d => w d.1)).sum_eq]
    have group (vs : List (Fin n)) :
      ((vs.flatMap (fun v => (G.neighbors v).map (v, ·))).map (fun d => w d.1)).sum =
        3 * (vs.map w).sum := by
      induction vs with
      | nil => simp
      | cons v vs ih =>
        simp [List.flatMap_cons,List.map_map,Function.comp_def,G.cubic,ih,mul_add]
        ring
    rw [group]
    congr 1
  rw [← repeated, ← (orientations G).sum_comp (fun d : Dart G => w d.val.1),
      ← (orientations G).sum_comp (fun d : Dart G => if region d.val.1 && !region d.val.2 then spin P d.val.1 else 0),
      Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change w (src G e) + w (dst G e) = _
  change _ = (if region (src G e) && !region (dst G e) then spin P (src G e) else 0) +
    (if region (dst G e) && !region (src G e) then spin P (dst G e) else 0)
  have cross := P.cross _ _ (adjacent G e.val)
  change P.part (dst G e) = !P.part (src G e) at cross
  cases hs : region (src G e) <;> cases ht : region (dst G e) <;>
    cases c : P.part (src G e) <;> simp [w,hs,ht,spin,cross,c]

/-- The initial high region of centroids at an integer level has signed
mass exactly one third its boundary length, including all components. -/
theorem layer_disk_mass (P : Bipartition G) (r : Face G) (h : Nat) :
    let region (x : Fin n) := decide (h ≤ level P r x)
    3 * (∑ x : Fin n, if region x then spin P x else 0) =
      (Finset.univ.filter (fun d : Dart G => region d.val.1 && !region d.val.2)).card := by
  classical
  dsimp only
  erw [three_times_mass P]
  rw [← Finset.sum_filter]
  trans ∑ _d ∈ Finset.univ.filter (fun d : Dart G => decide (h ≤ level P r d.val.1) && !decide (h ≤ level P r d.val.2)), (1 : ℤ)
  · apply Finset.sum_congr rfl
    intro d hd
    have cond := (Finset.mem_filter.mp hd).2
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at cond
    by_cases col : P.part d.val.1 = false
    · simp [spin,col]
    · have second : P.part d.val.2 = false := by simp [P.cross _ _ (adjacent G d),Bool.eq_true_of_not_eq_false col]
      have := level_step r (G.symmetric _ _ (adjacent G d)) second
      omega
  · simp

def boundaryLength (R : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun d : Dart G => R d.val.1 && !R d.val.2)).card

/-- A union of high components may be chosen without specifying a planar disk
decomposition. Only actual neighbours in the high set matter. -/
theorem component_mass_of_order (P : Bipartition G) (p : Fin n → Nat)
    (mono : ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x) (h : Nat) (R : Fin n → Bool)
    (high : ∀ x, R x = true → h ≤ p x)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → h ≤ p y → R y = true) :
    3 * (∑ x : Fin n, if R x then spin P x else 0) = (boundaryLength (G := G) R : ℤ) := by
  rw [three_times_mass P R,← Finset.sum_filter]
  unfold boundaryLength
  trans ∑ _d ∈ Finset.univ.filter (fun d : Dart G => R d.val.1 && !R d.val.2), (1 : ℤ)
  · apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hd).2
    have low : ¬h ≤ p d.val.2 := fun hh => by
      have := closed _ _ hx (adjacent G d) hh
      simp [this] at hy
    have hi := high _ hx
    cases col : P.part d.val.1 with
    | false => simp [spin,col]
    | true =>
      have opp : P.part d.val.2 = false := by simp [P.cross _ _ (adjacent G d),col]
      have := mono _ _ (G.symmetric _ _ (adjacent G d)) opp
      omega
  · simp

theorem component_mass (P : Bipartition G) (r : Face G) (h : Nat) (R : Fin n → Bool)
    (high : ∀ x, R x = true → h ≤ level P r x)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → h ≤ level P r y → R y = true) :
    3 * (∑ x : Fin n, if R x then spin P x else 0) = (boundaryLength (G := G) R : ℤ) :=
  component_mass_of_order P (level P r) (fun _ _ adj black => by
    rcases level_step r adj black with eq|eq <;> omega) h R high closed

noncomputable def correction (P : Bipartition G) (s : Face G → Bool) (b : Bool)
    (R : Fin n → Bool) : ℤ := by
  classical
  exact ∑ x : Fin n, ((if Strict s b x ∧ !R x then spin P x else 0) -
    (if R x ∧ ¬Strict s b x then spin P x else 0))

/-- The correction counts exactly vertices added to and removed from the
reference region. Both the region and the proposed cut use original cells. -/
theorem corrected_charge_of_order (P : Bipartition G) (p : Fin n → Nat)
    (mono : ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x) (h : Nat)
    (R : Fin n → Bool) (s : Face G → Bool) (b : Bool)
    (high : ∀ x, R x = true → h ≤ p x)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → h ≤ p y → R y = true) :
    -3 * charge P s b = boundaryLength (G := G) R + 3 * correction P s b R := by
  classical
  rw [← component_mass_of_order P p mono h R high closed,← mul_add]
  have eq : -charge P s b = (∑ x : Fin n, if R x then spin P x else 0) + correction P s b R := by
    unfold charge correction
    rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hs : Strict s b x <;> cases hr : R x <;> cases hp : P.part x <;> simp [hs,hr,hp,spin]
  omega

theorem corrected_charge (P : Bipartition G) (r : Face G) (h : Nat)
    (R : Fin n → Bool) (s : Face G → Bool) (b : Bool)
    (high : ∀ x, R x = true → h ≤ level P r x)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → h ≤ level P r y → R y = true) :
    -3 * charge P s b = boundaryLength (G := G) R + 3 * correction P s b R :=
  corrected_charge_of_order P (level P r) (fun _ _ adj black => by
    rcases level_step r adj black with eq|eq <;> omega) h R s b high closed

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.layer_disk_mass
#print axioms HeZhang.FacialMap.Sphere.corrected_charge
