import HeZhangSphere.Branch222ThirdPort

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem unshared_side {x b : Fin n} {g : Face G} (xg : x ∈ g.val)
    (xb : b ∈ G.neighbors x) (bg : b ∉ g.val) {e : Edge G} (hit : atVertex x e)
    (miss : ¬atVertex b e) : left G e = g ∨ right G e = g := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have touch : Touch g.val (src G e) (dst G e) := by
    rcases hit with eq|eq
    · subst x; exact Branch411.external_touch xg xb bg adj (fun eq => miss (Or.inr eq))
    · subst x; exact (Branch411.external_touch xg xb bg (G.symmetric _ _ adj) (fun eq => miss (Or.inl eq))).symm
  exact touch.imp (faceOf_eq G).mpr (faceOf_eq G).mpr

theorem splice_occupancy (f : Fin n → ℚ) (b x y : Fin n) (g : Face G) :
    occupancyQ P (splice P f b x y) g = occupancyQ P f g +
      (if x ∈ g.val then 1 else 0) + (if y ∈ g.val then 1 else 0) - (if b ∈ g.val then 1 else 0) := by
  have back : anchorPotential P (splice P f b x y) b = anchorPotential P (anchorPotential P f x) y := by
    funext v; simp [anchorPotential,splice]
  have val := anchor_occupancy P (splice P f b x y) b g
  rw [back,anchor_occupancy,anchor_occupancy] at val; linarith

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The true two high neighbors and the remaining selected base determine
the four-edge splice at a one-third stop. -/
theorem third_from_strands_with_bands {u : Face G} {b : Fin n} (h : Branch330.Third P r u b)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (arrive : ∀ x, Touch u.val b x → ∃ i p : Face G, x ∈ i.val ∧ b ∉ i.val ∧
      height P r (corner i) = height P r (corner u)+6 ∧ Strand P r i (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      ∃ i j : Face G, CommonBands P r u i j f ∧
        ∃ c : Face G → ZMod 3, (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨k,rfl⟩ := L.corners u h.incident
  obtain ⟨a,d,ad,ka,kd⟩ := (by decide : ∀ k : Fin 3, ∃ a d, a ≠ d ∧ k ≠ a ∧ k ≠ d) k
  obtain ⟨c,proper⟩ := face_three_color G
  have strand {l : Fin 3} (ne : k ≠ l) : ∃ i p : Face G, L.nbr l ∈ i.val ∧ b ∉ i.val ∧
      height P r (corner i) = height P r (corner (L.face k))+6 ∧
      Strand P r i (corner p) ∧ c p = c i ∧ arity P r p = 0 := by
    obtain ⟨i,p,xi,bi,hi,path⟩ := arrive _ ((L.touches _ _).mpr ne)
    exact ⟨i,p,xi,bi,hi,path,path.endpoint P r c proper⟩
  obtain ⟨i,p,xi,bi,hi,ap,cp,p0⟩ := strand ka
  obtain ⟨j,t,yj,bj,hj,bt,ct,t0⟩ := strand kd
  have ci := tip_color L c proper xi bi
  have cj := tip_color L c proper yj bj
  have far {l m : Fin 3} (lm : l ≠ m) : c (L.face l) ≠ c (L.face m) :=
    fun eq => lm (L.faces (around_distinct G c proper (L.incident l) (L.incident m) eq))
  have cij : c i ≠ c j := fun eq => far ad (ci.symm.trans (eq.trans cj))
  have cr := two_high_color P r c proper ((neighbor_on_corner L k a).mpr ka) ((neighbor_on_corner L k d).mpr kd)
    (fun eq => ad (L.nbrs eq)) (by simp [P.cross _ _ (L.adjacent a),h.black])
    (by simp [P.cross _ _ (L.adjacent d),h.black]) (h.rise _ ((L.touches _ _).mpr ka)) (h.rise _ ((L.touches _ _).mpr kd))
  have rp : r ≠ p := fun eq => far ka (cr.trans ((congrArg c eq).trans (cp.trans ci)))
  have rt : r ≠ t := fun eq => far kd (cr.trans ((congrArg c eq).trans (ct.trans cj)))
  have pt : p ≠ t := fun eq => cij (cp.symm.trans ((congrArg c eq).trans ct))
  obtain ⟨m,f,rep⟩ := Branch330.root_to_third P r h
  obtain ⟨F,bin,cost,band,low,occ,H,bands,binH,fixed,upper⟩ := three_transfers_with_bands P r c proper rep hi hj ap bt cij
  have old := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.2
  have sizes := balanced_sizes part ac bc cc qa qb qc
  have balance := three_holes P r rp rt pt p0 t0 none (old.trans sizes.2.2.symm)
  have counts (g : Face G) : occupancyQ P F g = 1 -
      (if g = L.face k then 1 else 0) - (if g = i then 1 else 0) - (if g = j then 1 else 0) := by
    rw [occ,balance g]
  have ij : i ≠ j := fun e => cij (congrArg c e)
  have iu : i ≠ L.face k := fun e => bi (e ▸ L.incident k)
  have ju : j ≠ L.face k := fun e => bj (e ▸ L.incident k)
  have ei : occupancyQ P F i = 0 := by simp [counts,iu,ij]
  have ej : occupancyQ P F j = 0 := by simp [counts,ju,Ne.symm ij]
  have empty (e : Edge G) (on : atVertex (L.nbr a) e ∨ atVertex (L.nbr d) e) (off : ¬atVertex b e) :
      load P F e = 0 := by
    rcases on with hit|hit
    · exact empty_at_hole P F bin ei (unshared_side xi (G.symmetric _ _ (L.adjacent a)) bi hit off)
    · exact empty_at_hole P F bin ej (unshared_side yj (G.symmetric _ _ (L.adjacent d)) bj hit off)
  have base (e : Edge G) (be : atVertex b e) (xe : ¬atVertex (L.nbr a) e) (ye : ¬atVertex (L.nbr d) e) :
      load P F e = 1 := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    have pair : (src G e = b ∧ dst G e = L.nbr k) ∨ (src G e = L.nbr k ∧ dst G e = b) := by
      have other {v} (vb : v ∈ G.neighbors b) (atV : atVertex v e) : v = L.nbr k := by
        obtain ⟨l,rfl⟩ := L.neighbors _ vb
        have la : l ≠ a := fun eq => xe (eq ▸ atV)
        have ld : l ≠ d := fun eq => ye (eq ▸ atV)
        exact congrArg L.nbr (by omega : l = k)
      rcases be with eq|eq
      · exact Or.inl ⟨eq,other (eq ▸ adj) (Or.inr rfl)⟩
      · exact Or.inr ⟨other (eq ▸ G.symmetric _ _ adj) (Or.inl rfl),eq⟩
    have levels := third_base_levels P r L k h
    have smallB := low b (by omega)
    have smallN := low (L.nbr k) (by omega)
    have same : load P F e = load P f e := by
      rcases pair with ⟨v,w⟩|⟨v,w⟩ <;> simp [load,v,w,smallB,smallN]
    have avoid (g : Face G) (side : g ∈ sides e) : c g ≠ c r := by
      obtain ⟨l,v⟩ := side_contains side
      have both : b ∈ g.val ∧ L.nbr k ∈ g.val := by rcases pair with ⟨s,t⟩|⟨s,t⟩ <;> simp_all only [and_self]
      intro eq
      have eqG := around_distinct G c proper both.1 h.incident (eq.trans cr.symm)
      exact (neighbor_on_corner L k k).mp (eqG ▸ both.2) rfl
    rw [same,rep.preserves_base P r c proper e (avoid _ (by simp [sides])) (avoid _ (by simp [sides]))]
    unfold Branch411.initial; rw [height_load]
    apply if_pos
    change level P r (src G e) ≠ level P r (dst G e)
    rcases pair with ⟨v,w⟩|⟨v,w⟩ <;> rw [v,w] <;> omega
  obtain ⟨newBin,nc⟩ := fill_path P F bin (fun e => ad (L.nbrs e)) (L.adjacent a) (L.adjacent d) empty base
  refine ⟨_,newBin,?_,?_,i,j,?_,c,proper,cij⟩
  · rw [nc,cost,initial_support]; exact old
  · intro g
    have incidence := third_splice_incidence L ka kd ad xi bi yj bj g
    rw [splice_occupancy,counts]; linarith
  · let d₀ := height P r (corner (L.face k))/6
    have bBand : level P r b = d₀ := (third_base_levels P r L k h).1
    have atBand {l : Fin 3} (kl : k ≠ l) : level P r (L.nbr l) = d₀ := by
      have hv := h.rise _ ((L.touches _ _).mpr kl)
      have lv := height_of_radius P r ((neighbor_on_corner L k l).mpr kl)
      have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
      have md := height_mod P r (corner (L.face k))
      simp [phase,white] at lv md
      unfold d₀ level
      omega
    have aBand := atBand ka
    have dBand := atBand kd
    have outside {v : Fin n} (fixed : level P r v ≠ d₀) :
        splice P F b (L.nbr a) (L.nbr d) v = F v := by
      have vb : v ≠ b := fun eq => fixed (eq.symm ▸ bBand)
      have va : v ≠ L.nbr a := fun eq => fixed (eq.symm ▸ aBand)
      have vd : v ≠ L.nbr d := fun eq => fixed (eq.symm ▸ dBand)
      simp [splice,anchorPotential,vb,va,vd]
    refine ⟨m,f,H,rep,bands,binH,fixed,?_,?_,?_⟩
    · intro v hv
      exact (outside hv.ne).trans (low v (by omega))
    · intro v hv
      exact (outside hv.ne').trans (upper v hv.le)
    · intro v hv
      have ab : L.nbr a ≠ b := (unequal G (dartOf G (L.adjacent a))).symm
      have db : L.nbr d ≠ b := (unequal G (dartOf G (L.adjacent d))).symm
      have ade : L.nbr a ≠ L.nbr d := fun eq => ad (L.nbrs eq)
      have wa : P.part (L.nbr a) = true := by simp [P.cross _ _ (L.adjacent a),h.black]
      have wd : P.part (L.nbr d) = true := by simp [P.cross _ _ (L.adjacent d),h.black]
      rw [splice,anchorPotential,anchorPotential,band v hv,initial,hv]
      by_cases vb : v = b
      · subst v; simp [ab.symm,db.symm,signed,h.black]; linarith
      by_cases va : v = L.nbr a
      · subst v; simp [ab,ade,signed,wa]
      by_cases vd : v = L.nbr d
      · subst v; simp [db,ade.symm,signed,wd]
      simp [vb,va,vd]

theorem third_from_strands {u : Face G} {b : Fin n} (h : Branch330.Third P r u b)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (arrive : ∀ x, Touch u.val b x → ∃ i p : Face G, x ∈ i.val ∧ b ∉ i.val ∧
      height P r (corner i) = height P r (corner u)+6 ∧ Strand P r i (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1 := by
  obtain ⟨f,bin,cost,unit,_⟩ := third_from_strands_with_bands P r part ac bc cc qa qb qc h ra sq none arrive
  exact ⟨f,bin,cost,unit⟩

theorem third_unit {u : Face G} {b : Fin n} (h : Branch330.Third P r u b)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (ends : ∀ v : Fin n, ¬CenterPeak P r v) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1 := by
  apply third_from_strands P r part ac bc cc qa qb qc h ra sq none
  intro x tx
  obtain ⟨i,xi,bi,rise,z,path⟩ := (Branch330.third_entrance P r h tx).resolve_left (ends _)
  cases z with
  | corner p => exact ⟨i,p,xi,bi,rise,path⟩
  | center v =>
    obtain ⟨c,proper⟩ := face_three_color G
    exact False.elim (ends v (path.endpoint P r c proper))

theorem single_third_unit {u : Face G} {b : Fin n} (h : Branch330.Third P r u b)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (single : ∀ v : Fin n, Branch330.Critical P r (center v) → v = b) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1 :=
  third_unit P r part ac bc cc qa qb qc h ra sq none
    (no_fractional_peak_of_single_stop P r part ac bc cc qa qb qc ra sq none single)

#print axioms single_third_unit
#print axioms third_from_strands_with_bands
end HeZhang.FacialMap.Sphere.Branch222
