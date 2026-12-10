import HeZhangSphere.EarProfile
import HeZhangSphere.Branch600Ascent

namespace HeZhang.FacialMap.Sphere
open Site Fold Branch600
open Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private def FlatAt (h : ℕ) (x : Fin n) : Prop :=
  ∀ q : Face G, x ∈ q.val → height P r (corner q) = 6*h

/-- Black triangles all of whose actual corners lie on the lower
boundary of an integer band. -/
noncomputable def flatBlackTriangles (h : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => P.part x = false ∧ FlatAt P r h x)

theorem mem_flatBlackTriangles {h : ℕ} {x : Fin n} :
    x ∈ flatBlackTriangles P r h ↔ P.part x = false ∧
      ∀ q : Face G, x ∈ q.val → height P r (corner q) = 6*h := by
  classical
  simp [flatBlackTriangles,FlatAt]

private def MixedBand (h : ℕ) (x : Fin n) : Prop :=
  (∃ q : Face G, x ∈ q.val ∧ height P r (corner q) = 6*h) ∧
  ∃ q : Face G, x ∈ q.val ∧ height P r (corner q) = 6*(h+1)

private def BandEdge (h : ℕ) (e : Edge G) : Prop :=
  (∃ q ∈ sides e, height P r (corner q) = 6*h) ∧
  ∃ q ∈ sides e, height P r (corner q) = 6*(h+1)

private theorem corner_of_shell {h : ℕ} {x : Fin n} (hx : level P r x = h)
    {q : Face G} (xq : x ∈ q.val) :
    height P r (corner q) = 6*h ∨ height P r (corner q) = 6*(h+1) := by
  have res := height_mod P r (center x)
  have rad := height_of_radius P r xq
  unfold level at hx
  cases col : P.part x <;> simp [phase,col] at res rad <;> omega

private theorem shell_of_mixed {h : ℕ} {x : Fin n} (hx : MixedBand P r h x) :
    level P r x = h := by
  obtain ⟨⟨a,xa,ah⟩,b,xb,bh⟩ := hx
  have ra := height_of_radius P r xa
  have rb := height_of_radius P r xb
  unfold level
  cases col : P.part x <;> simp [phase,col,ah,bh] at ra rb <;> omega

private theorem link_sides {x : Fin n} (L : Link (G := G) x) (j : Fin 3) :
    sides (undirected (dartOf G (L.adjacent j))) = {L.face (j+1),L.face (j+2)} := by
  classical
  let d := dartOf G (L.adjacent j)
  rw [dart_sides]
  have owner {i} (t : i ≠ j) :
      faceOf G d = L.face i ∨ faceOf G (reverseDart G d) = L.face i :=
    ((L.touches i j).mpr t).imp ((faceOf_eq G).mpr) ((faceOf_eq G).mpr)
  have ne : L.face (j+1) ≠ L.face (j+2) :=
    fun e => (by decide : ∀ j : Fin 3, j+1 ≠ j+2) j (L.faces e)
  rcases owner ((by decide : ∀ j : Fin 3, j+1 ≠ j) j) with a|a <;>
    rcases owner ((by decide : ∀ j : Fin 3, j+2 ≠ j) j) with b|b
  · exact False.elim (ne (a.symm.trans b))
  · change {faceOf G d,faceOf G (reverseDart G d)} = _
    rw [a,b]
  · change {faceOf G d,faceOf G (reverseDart G d)} = _
    rw [a,b,Finset.pair_comm]
  · exact False.elim (ne (a.symm.trans b))

private theorem local_band_count (h : ℕ) (x : Fin n) :
    (∑ e : Edge G, if atVertex x e ∧ BandEdge P r h e then (1 : ℤ) else 0) =
      if MixedBand P r h x then 2 else 0 := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) x
  let S := (Finset.univ : Finset (Edge G)).filter (atVertex x)
  let spoke (j : Fin 3) : ↥S := ⟨undirected (dartOf G (L.adjacent j)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dart_incident _).1⟩⟩
  have inj : Function.Injective spoke := by
    intro i j eq
    apply L.nbrs
    have E := congrArg (fun k : ↥S => k.val.val.val) eq
    change (undirected (dartOf G (L.adjacent i))).val.val =
      (undirected (dartOf G (L.adjacent j))).val.val at E
    rw [edge_pair,edge_pair] at E
    change edge x (L.nbr i) = edge x (L.nbr j) at E
    unfold edge at E
    split at E <;> split at E <;> simp_all
  have surj : Function.Surjective spoke := by
    intro e
    rcases (Finset.mem_filter.mp e.property).2 with source|target
    · have adj : dst G e.val ∈ G.neighbors x := by
        rw [← source]
        exact adjacent G e.val.val
      obtain ⟨j,hj⟩ := L.neighbors _ adj
      have ne : x ≠ dst G e.val := by
        rw [← source]
        exact ne_of_lt e.val.property
      have endAt : atVertex (L.nbr j) (spoke j).val :=
        (dart_incident (dartOf G (L.adjacent j))).2
      rw [hj] at endAt
      exact ⟨j,Subtype.ext
        (primal_pair_unique ne (dart_incident _).1 endAt (Or.inl source) (Or.inr rfl))⟩
    · have adj : src G e.val ∈ G.neighbors x := by
        rw [← target]
        exact G.symmetric _ _ (adjacent G e.val.val)
      obtain ⟨j,hj⟩ := L.neighbors _ adj
      have ne : x ≠ src G e.val := by
        rw [← target]
        exact ne_of_gt e.val.property
      have endAt : atVertex (L.nbr j) (spoke j).val :=
        (dart_incident (dartOf G (L.adjacent j))).2
      rw [hj] at endAt
      exact ⟨j,Subtype.ext
        (primal_pair_unique ne (dart_incident _).1 endAt (Or.inr target) (Or.inl rfl))⟩
  let E := Equiv.ofBijective spoke ⟨inj,surj⟩
  have key :
      (∑ e : Edge G, if atVertex x e ∧ BandEdge P r h e then (1 : ℤ) else 0) =
      ∑ j : Fin 3, if BandEdge P r h (spoke j).val then 1 else 0 := by
    simp_rw [show ∀ e : Edge G, (if atVertex x e ∧ BandEdge P r h e then (1 : ℤ) else 0) =
      if atVertex x e then (if BandEdge P r h e then 1 else 0) else 0 by
        intro e; split <;> simp_all]
    rw [←Finset.sum_filter,←Finset.sum_coe_sort S]
    exact (E.sum_comp (fun e => if BandEdge P r h e.val then (1 : ℤ) else 0)).symm
  rw [key]
  by_cases mix : MixedBand P r h x
  · rw [if_pos mix]
    have lev := shell_of_mixed P r mix
    let lo (i : Fin 3) := decide (height P r (corner (L.face i)) = 6*h)
    have high (i : Fin 3) : height P r (corner (L.face i)) = 6*(h+1) ↔ lo i = false := by
      rcases corner_of_shell P r lev (L.incident i) with ha|ha
      · simp [lo,ha,show 6*h ≠ 6*(h+1) by omega]
      · simp [lo,ha,show 6*(h+1) ≠ 6*h by omega]
    have edge (j : Fin 3) : BandEdge P r h (spoke j).val ↔ lo (j+1) ≠ lo (j+2) := by
      change (∃ q ∈ sides (undirected (dartOf G (L.adjacent j))), _) ∧
        (∃ q ∈ sides (undirected (dartOf G (L.adjacent j))), _) ↔ _
      rw [link_sides L j]
      simp only [Finset.mem_insert,Finset.mem_singleton,exists_eq_or_imp,exists_eq_left,high]
      have lo_read (i : Fin 3) : height P r (corner (L.face i)) = 6*h ↔ lo i = true := by simp [lo]
      rw [lo_read,lo_read]
      cases lo (j+1) <;> cases lo (j+2) <;> decide
    obtain ⟨⟨a,xa,ah⟩,b,xb,bh⟩ := mix
    obtain ⟨i,hi⟩ := L.corners a xa
    obtain ⟨j,hj⟩ := L.corners b xb
    have yes : lo i = true := by simp [lo,hi,ah]
    have no : lo j = false := (high j).mp (congrArg (fun q => height P r (corner q)) hj |>.trans bh) 
    have table : ∀ t : Fin 3 → Bool, (∃ i, t i = true) → (∃ j, t j = false) →
        (∑ j : Fin 3, if t (j+1) ≠ t (j+2) then (1 : ℤ) else 0) = 2 := by
      letI {p : (Fin 3 → Bool) → Prop} [DecidablePred p] : Decidable (∀ i, p i) :=
        Fintype.decidableForallFintype
      decide
    simpa only [edge] using table lo ⟨i,yes⟩ ⟨j,no⟩
  · have none (j : Fin 3) : ¬BandEdge P r h (spoke j).val := by
      rintro ⟨⟨a,ma,ah⟩,b,mb,bh⟩
      have contact {q : Face G} (hq : q ∈ sides (spoke j).val) : x ∈ q.val := by
        rcases (Finset.mem_filter.mp (spoke j).property).2 with f|f
        · exact f ▸ (side_contains hq).1
        · exact f ▸ (side_contains hq).2
      exact mix ⟨⟨a,contact ma,ah⟩,b,contact mb,bh⟩
    simp [none,mix]

private theorem mixed_spin_zero (h : ℕ) :
    (∑ x : Fin n, if MixedBand P r h x then spin P x else 0) = 0 := by
  classical
  have at_sum (e : Edge G) :
      (∑ x : Fin n, if atVertex x e ∧ BandEdge P r h e then spin P x else 0) = 0 := by
    have diff : src G e ≠ dst G e := ne_of_lt e.property
    have opp := P.cross _ _ (adjacent G e.val)
    have ant : spin P (src G e) + spin P (dst G e) = 0 := by
      change P.part (dst G e) = !P.part (src G e) at opp
      cases col : P.part (src G e) <;> simp [spin,opp,col]
    by_cases edge : BandEdge P r h e
    · simp only [edge,and_true,atVertex]
      simp_rw [show ∀ x : Fin n, (if src G e = x ∨ dst G e = x then spin P x else 0) =
        (if x = src G e then spin P x else 0)+(if x = dst G e then spin P x else 0) by
          intro x
          by_cases a : x = src G e <;> by_cases b : x = dst G e <;> simp_all [eq_comm]]
      simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] using ant
    · simp [edge]
  have weighted (x : Fin n) :
      (∑ e : Edge G, if atVertex x e ∧ BandEdge P r h e then spin P x else 0) =
        2 * (if MixedBand P r h x then spin P x else 0) := by
    have count := local_band_count P r h x
    have scaled := congrArg (fun z : ℤ => z * spin P x) count
    change ((∑ e : Edge G, if atVertex x e ∧ BandEdge P r h e then (1 : ℤ) else 0) * spin P x) =
      (if MixedBand P r h x then 2 else 0) * spin P x at scaled
    rw [Finset.sum_mul] at scaled
    simpa only [ite_mul,mul_ite,one_mul,zero_mul,mul_zero] using scaled
  have total : (∑ x : Fin n, 2 * (if MixedBand P r h x then spin P x else 0)) = 0 := by
    simp_rw [←weighted]
    rw [Finset.sum_comm]
    simp [at_sum]
  rw [←Finset.mul_sum] at total
  omega

private theorem flat_white_low_peak {h : ℕ} {x : Fin n} (hx : level P r x = h)
    (white : P.part x = true) (flat : FlatAt P r h x) : CenterPeak P r x := by
  have res := height_mod P r (center x)
  unfold level at hx
  simp [phase,white] at res
  have atH : height P r (center x) = 6*h+4 := by omega
  refine ⟨fun q xq => by have := flat q xq; omega,?_⟩
  intro y xy
  obtain ⟨q,_,_,xq,yq,_,_⟩ := edge_faces xy
  have black : P.part y = false := by simp [P.cross _ _ xy,white]
  have rad := height_of_radius P r yq
  simp [phase,black,flat q xq] at rad
  omega

/-- White centroid peaks in the band between the two consecutive
integer corner heights. -/
noncomputable def whiteBandPeaks (h : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = true ∧ level P r x = h ∧ CenterPeak P r x)

theorem mem_whiteBandPeaks {h : ℕ} {x : Fin n} :
    x ∈ whiteBandPeaks P r h ↔
      P.part x = true ∧ level P r x = h ∧ CenterPeak P r x := by
  simp [whiteBandPeaks]

private theorem white_band_peak_flat {h : ℕ} {x : Fin n}
    (hx : x ∈ whiteBandPeaks P r h) : FlatAt P r h x := by
  obtain ⟨_,lev,peak⟩ := (mem_whiteBandPeaks P r).mp hx
  intro q xq
  have sides := corner_of_shell P r lev xq
  have above := peak.1 q xq
  unfold level at lev
  omega

private theorem shell_mass (h : ℕ) :
    (∑ x : Fin n, if level P r x = h then spin P x else 0) =
      ((flatBlackTriangles P r h).card : ℤ) - ((fullEars P r (h+1)).card : ℤ) -
        ((whiteBandPeaks P r h).card : ℤ) := by
  classical
  have term (x : Fin n) :
      (if level P r x = h then spin P x else 0) =
        (if x ∈ flatBlackTriangles P r h then 1 else 0) -
        (if x ∈ fullEars P r (h+1) then 1 else 0) -
        (if x ∈ whiteBandPeaks P r h then 1 else 0) +
        (if MixedBand P r h x then spin P x else 0) := by
    have black_mem (hx : x ∈ flatBlackTriangles P r h) :
        level P r x = h ∧ spin P x = 1 ∧ ¬MixedBand P r h x := by
      obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp hx
      obtain ⟨q,xq,eq⟩ := black_has_low_corner P r black
      refine ⟨?_,by simp [spin,black],?_⟩
      · have hq := flat q xq
        unfold level; omega
      · rintro ⟨_,q,xq,qh⟩
        have := flat q xq; omega
    have ear_mem (hx : x ∈ fullEars P r (h+1)) :
        level P r x = h ∧ spin P x = -1 ∧ ¬MixedBand P r h x := by
      obtain ⟨white,close,flat⟩ := (mem_fullEars P r).mp hx
      refine ⟨?_,by simp [spin,white],?_⟩
      · unfold level; omega
      · rintro ⟨⟨q,xq,qh⟩,_⟩
        have := flat q xq; omega
    have peak_mem (hx : x ∈ whiteBandPeaks P r h) :
        level P r x = h ∧ spin P x = -1 ∧ ¬MixedBand P r h x := by
      obtain ⟨white,lev,_⟩ := (mem_whiteBandPeaks P r).mp hx
      refine ⟨lev,by simp [spin,white],?_⟩
      rintro ⟨_,q,xq,qh⟩
      have := white_band_peak_flat P r hx q xq
      omega
    by_cases lo : x ∈ flatBlackTriangles P r h
    · obtain ⟨lev,sgn,mix⟩ := black_mem lo
      have noEar : x ∉ fullEars P r (h+1) := fun m => by have := (ear_mem m).2.1; omega
      have noPeak : x ∉ whiteBandPeaks P r h := fun m => by have := (peak_mem m).2.1; omega
      simp [lo,lev,sgn,mix,noEar,noPeak]
    by_cases ear : x ∈ fullEars P r (h+1)
    · obtain ⟨lev,sgn,mix⟩ := ear_mem ear
      have noPeak : x ∉ whiteBandPeaks P r h := by
        intro m
        obtain ⟨L⟩ := link_exists (G := G) x
        have bottom := white_band_peak_flat P r m (L.face 0) (L.incident 0)
        have top := ((mem_fullEars P r).mp ear).2.2 (L.face 0) (L.incident 0)
        omega
      simp [lo,ear,lev,sgn,mix,noPeak]
    by_cases peak : x ∈ whiteBandPeaks P r h
    · obtain ⟨lev,sgn,mix⟩ := peak_mem peak
      simp [lo,ear,peak,lev,sgn,mix]
    by_cases mix : MixedBand P r h x
    · simp [lo,ear,peak,mix,shell_of_mixed P r mix]
    suffices noShell : level P r x ≠ h by simp [lo,ear,peak,mix,noShell]
    intro lev
    have flat : FlatAt P r h x ∨ FlatAt P r (h+1) x := by
      by_cases a : ∃ q : Face G, x ∈ q.val ∧ height P r (corner q) = 6*h
      · exact Or.inl (fun q xq => (corner_of_shell P r lev xq).resolve_right
          (fun hq => mix ⟨a,q,xq,hq⟩))
      · exact Or.inr (fun q xq => (corner_of_shell P r lev xq).resolve_left
          (fun hq => a ⟨q,xq,hq⟩))
    cases col : P.part x
    · rcases flat with low|high
      · exact lo ((mem_flatBlackTriangles P r).mpr ⟨col,low⟩)
      · obtain ⟨q,xq,qh⟩ := black_has_low_corner P r col
        have hh := high q xq
        unfold level at lev
        omega
    · rcases flat with low|high
      · exact peak ((mem_whiteBandPeaks P r).mpr ⟨col,lev,flat_white_low_peak P r lev col low⟩)
      · have res := height_mod P r (center x)
        simp [phase,col] at res
        unfold level at lev
        exact ear ((mem_fullEars P r).mpr ⟨col,by omega,high⟩)
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    mixed_spin_zero P r h,add_zero]
  simp [←Finset.sum_filter,Finset.filter_mem_eq_inter]

/-- Exact change in the sign-reversed charge of a corner threshold.
Mixed triangles cancel by counting the actual edges between the two
corner heights. White centroid peaks contribute one apiece. -/
theorem full_level_mass_step_with_peaks (h : ℕ) :
    -charge P (fun q => decide (6*(h+1) ≤ height P r (corner q))) true -
      (-charge P (fun q => decide (6*h ≤ height P r (corner q))) true) =
        ((fullEars P r h).card : ℤ) - ((flatBlackTriangles P r h).card : ℤ) +
          ((whiteBandPeaks P r h).card : ℤ) := by
  classical
  let above (j : ℕ) : ℤ := ∑ x : Fin n, if j ≤ level P r x then spin P x else 0
  let D (j : ℕ) : ℤ := -charge P (fun q => decide (6*j ≤ height P r (corner q))) true
  have exact_mass (j : ℕ) : D j + ((fullEars P r j).card : ℤ) = above j := by
    have a := full_level_mass P r j
    have b := layer_disk_mass P r j
    change 3*(D j + ((fullEars P r j).card : ℤ)) =
      (boundaryLength (G := G) (fun x => decide (j ≤ level P r x)) : ℤ) at a
    have bm : 3 * above j =
        (boundaryLength (G := G) (fun x => decide (j ≤ level P r x)) : ℤ) := by
      simpa only [above,boundaryLength,decide_eq_true_eq] using b
    omega
  have diff : above h - above (h+1) =
      (∑ x : Fin n, if level P r x = h then spin P x else 0) := by
    unfold above
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases a : level P r x = h
    · simp [a]
    · by_cases b : h+1 ≤ level P r x
      · simp [a,b,show h ≤ level P r x by omega]
      · simp [a,b,show ¬ h ≤ level P r x by omega]
  have a := exact_mass h
  have b := exact_mass (h+1)
  have c := shell_mass P r h
  change D (h+1) - D h = _
  omega

/-- The charge change in a band without centroid peaks. -/
theorem full_level_mass_step (h : ℕ) (noPeak : ∀ x, ¬CenterPeak P r x) :
    -charge P (fun q => decide (6*(h+1) ≤ height P r (corner q))) true -
      (-charge P (fun q => decide (6*h ≤ height P r (corner q))) true) =
        ((fullEars P r h).card : ℤ) - ((flatBlackTriangles P r h).card : ℤ) := by
  have empty : whiteBandPeaks P r h = ∅ := by
    ext x
    simp [mem_whiteBandPeaks,noPeak x]
  simpa only [empty,Finset.card_empty,Nat.cast_zero,add_zero] using
    full_level_mass_step_with_peaks P r h

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.mem_flatBlackTriangles
#print axioms HeZhang.FacialMap.Sphere.mem_whiteBandPeaks
#print axioms HeZhang.FacialMap.Sphere.full_level_mass_step_with_peaks
#print axioms HeZhang.FacialMap.Sphere.full_level_mass_step
