import HeZhangSphere.Branch222Third
import HeZhangSphere.Parallel222SingleFractionUpper

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
open Branch330 (Via)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two integer peaks lie in different strict regions above the saddle. -/
structure CommonPeakSplit (u i j : Face G) (c : Face G → ZMod 3) (F : Fin n → ℚ) : Prop where
  peaks : ∃ (p t : Face G) (threshold : ℕ),
    threshold < 6*(height P r (corner u)/6)+6 ∧
    ((∃ v, level P r v = height P r (corner u)/6 ∧ F v = initial P r v - 1) →
      threshold < 6*(height P r (corner u)/6)+4) ∧
    (∀ g, arity P r g = 0 → c g = c i → g = p) ∧
    (∀ g, arity P r g = 0 → c g = c j → g = t) ∧
    ¬Via (fun z => threshold < height P r z) (corner p) (corner t)

/-- On the common band the one-third splice lowers its three specified
centroids; the two-thirds splice raises a black centroid with a full star. -/
structure TracedCommonBands (u i j : Face G) (F : Fin n → ℚ) : Prop extends CommonBands P r u i j F where
  junction :
    (∃ b x y z : Fin n, b ∈ u.val ∧ P.part b = false ∧ x ∈ G.neighbors b ∧ y ∈ G.neighbors b ∧ x ≠ y ∧
      level P r b = height P r (corner u)/6 ∧ level P r x = level P r b ∧ level P r y = level P r b ∧
      z ∈ G.neighbors b ∧ level P r z + 1 = level P r b ∧ F z = (level P r b : ℚ)-1 ∧
      ∀ v, level P r v = height P r (corner u)/6 →
        F v = initial P r v - if v = b ∨ v = x ∨ v = y then 1 else 0) ∨
    (∃ (b w : Fin n) (t : Face G), Branch330.TwoThirds P r u b w t ∧
      P.part b = false ∧ level P r b = height P r (corner u)/6 ∧
      (∀ e : Edge G, atVertex b e → load P F e = 1) ∧
      ∀ v, level P r v = height P r (corner u)/6 → F v = initial P r v + if v = b then 1 else 0)
  cut_unchanged : ∀ (s : Face G → Bool) (_k : ℚ),
    (∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = _k ∧ F (dst G e) = _k) →
    ∀ e : Edge G, s (left G e) ≠ s (right G e) → ∀ v, atVertex v e →
      level P r v = height P r (corner u)/6 → F v = initial P r v


private theorem strict_of_link_edges {v : Fin n} (L : Link (G := G) v) (s : Face G → Bool) (k : Fin 3)
    (lock : ∀ i, i ≠ k → let e := undirected (dartOf G (L.adjacent i)); s (left G e) = s (right G e)) :
    Strict s (s (L.face k)) v := by
  intro g vg
  obtain ⟨j,rfl⟩ := L.corners g vg
  by_cases jk : j = k
  · rw [jk]
  obtain ⟨i,ij,ik⟩ := (by decide : ∀ j k : Fin 3, j ≠ k → ∃ i, i ≠ j ∧ i ≠ k) j k jk
  let e := undirected (dartOf G (L.adjacent i))
  have side {a : Fin 3} (ai : a ≠ i) : L.face a ∈ sides e := by
    rw [show e = undirected (dartOf G (L.adjacent i)) from rfl,dart_sides]
    rcases (L.touches a i).mpr ai with h|h
    · simp [(faceOf_eq G (d := dartOf G (L.adjacent i))).mpr h]
    · simp [(faceOf_eq G (d := reverseDart G (dartOf G (L.adjacent i)))).mpr h]
  have same := lock i ik
  have eq {g : Face G} (on : g ∈ sides e) : s g = s (left G e) := by
    rcases Finset.mem_insert.mp on with h|h
    · rw [h]
    · rw [Finset.mem_singleton.mp h,same]
  exact (eq (side ij.symm)).trans (eq (side ik.symm)).symm

private theorem no_cut_at_splice_path {b x y : Fin n}
    (xb : x ∈ G.neighbors b) (yb : y ∈ G.neighbors b) (xy : x ≠ y)
    {s : Face G → Bool}
    (lock : ∀ e : Edge G, (atVertex x e ∨ atVertex y e) → ¬atVertex b e →
      s (left G e) = s (right G e)) :
    ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      ¬atVertex b e ∧ ¬atVertex x e ∧ ¬atVertex y e := by
  have crosses {v : Fin n} {e : Edge G} {t : Bool} (pure : Strict s t v) (atV : atVertex v e) :
      s (left G e) = s (right G e) := by
    obtain ⟨l₁,l₂⟩ := side_contains (show left G e ∈ sides e by simp [sides])
    obtain ⟨r₁,r₂⟩ := side_contains (show right G e ∈ sides e by simp [sides])
    rcases atV with hv|hv
    · exact (pure _ (hv ▸ l₁)).trans (pure _ (hv ▸ r₁)).symm
    · exact (pure _ (hv ▸ l₂)).trans (pure _ (hv ▸ r₂)).symm
  have arm {v : Fin n} (vb : v ∈ G.neighbors b) (which : v = x ∨ v = y) : ∃ t, Strict s t v := by
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨k,kb⟩ := L.neighbors b (G.symmetric _ _ vb)
    refine ⟨s (L.face k),strict_of_link_edges L s k ?_⟩
    intro i ik
    let d := dartOf G (L.adjacent i)
    let e := undirected d
    have off : ¬atVertex b e := by
      have vnb : v ≠ b := (unequal G (dartOf G vb)).symm
      have bni : b ≠ L.nbr i := fun h => ik (L.nbrs (h.symm.trans kb.symm))
      unfold atVertex src dst
      rw [show e.val.val = edge v (L.nbr i) from edge_pair d]
      unfold edge
      split <;> simp [vnb,vnb.symm,bni,bni.symm]
    have hit : atVertex v e := (dart_incident d).1
    exact lock e (which.elim (fun h => .inl (h ▸ hit)) (fun h => .inr (h ▸ hit))) off
  obtain ⟨tx,bx⟩ := arm xb (.inl rfl)
  obtain ⟨ty,by'⟩ := arm yb (.inr rfl)
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,ix⟩ := L.neighbors x xb
  obtain ⟨j,jy⟩ := L.neighbors y yb
  have ij : i ≠ j := fun eq => xy (ix.symm.trans ((congrArg L.nbr eq).trans jy))
  obtain ⟨k,all⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ a, a ≠ k → a = i ∨ a = j) i j ij
  have pb : Strict s (s (L.face k)) b := by
    apply strict_of_link_edges L s k
    intro a ak
    rcases all a ak with eq|eq
    · subst a
      exact crosses bx (ix ▸ (dart_incident (dartOf G (L.adjacent i))).2)
    · subst a
      exact crosses by' (jy ▸ (dart_incident (dartOf G (L.adjacent j))).2)
  exact fun e diff => ⟨fun hit => diff (crosses pb hit),fun hit => diff (crosses bx hit),fun hit => diff (crosses by' hit)⟩

private theorem unshared_side {x b : Fin n} {g : Face G} (xg : x ∈ g.val)
    (xb : b ∈ G.neighbors x) (bg : b ∉ g.val) {e : Edge G} (hit : atVertex x e)
    (miss : ¬atVertex b e) : left G e = g ∨ right G e = g := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have touch : Touch g.val (src G e) (dst G e) := by
    rcases hit with eq|eq
    · subst x; exact Branch411.external_touch xg xb bg adj (fun eq => miss (Or.inr eq))
    · subst x; exact (Branch411.external_touch xg xb bg (G.symmetric _ _ adj) (fun eq => miss (Or.inl eq))).symm
  exact touch.imp (faceOf_eq G).mpr (faceOf_eq G).mpr

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The true two high neighbors and the remaining selected base determine
the four-edge splice at a one-third stop. -/
theorem third_from_strands_with_traced_bands {u : Face G} {b : Fin n} (h : Branch330.Third P r u b)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (arrive : ∀ x, Touch u.val b x → ∃ i p : Face G, x ∈ i.val ∧ b ∉ i.val ∧
      height P r (corner i) = height P r (corner u)+6 ∧ Strand P r i (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      ∃ i j : Face G, TracedCommonBands P r u i j f ∧
        ∃ c : Face G → ZMod 3, (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧ CommonPeakSplit P r u i j c f := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨k,rfl⟩ := L.corners u h.incident
  obtain ⟨a,d,ad,ka,kd⟩ := (by decide : ∀ k : Fin 3, ∃ a d, a ≠ d ∧ k ≠ a ∧ k ≠ d) k
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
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
  have ta := (L.touches k a).mpr ka
  have td := (L.touches k d).mpr kd
  have peakSplit : CommonPeakSplit P r (L.face k) i j c (splice P F b (L.nbr a) (L.nbr d)) := by
    refine ⟨p,t,height P r (center b),?_,?_,?_,?_,third_integer_peaks_split P r h ta td
      (fun eq => ad (L.nbrs eq)) xi yj hi hj ap bt⟩
    · have sh := (Branch330.third_side_high P r h ta).1
      have md := height_mod P r (corner (L.face k))
      simp only [phase] at md
      omega
    · intro _
      have sh := (Branch330.third_side_high P r h ta).1
      have md := height_mod P r (corner (L.face k))
      simp only [phase] at md
      omega
    · intro g ar gc
      exact unique_arity_zero_of_classColor P r part ac bc cc qa qb qc ra sq none (gc.trans cp.symm) ar p0
    · intro g ar gc
      exact unique_arity_zero_of_classColor P r part ac bc cc qa qb qc ra sq none (gc.trans ct.symm) ar t0
  refine ⟨_,newBin,?_,?_,i,j,?_,c,proper,cij,
    (fun e => far ka (cr.trans (e.symm.trans ci))), (fun e => far kd (cr.trans (e.symm.trans cj))),peakSplit⟩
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
    have junction (v : Fin n) (hv : level P r v = d₀) :
        splice P F b (L.nbr a) (L.nbr d) v = initial P r v -
          if v = b ∨ v = L.nbr a ∨ v = L.nbr d then 1 else 0 := by
      have ab : L.nbr a ≠ b := (unequal G (dartOf G (L.adjacent a))).symm
      have db : L.nbr d ≠ b := (unequal G (dartOf G (L.adjacent d))).symm
      have ade : L.nbr a ≠ L.nbr d := fun eq => ad (L.nbrs eq)
      have wa : P.part (L.nbr a) = true := by simp [P.cross _ _ (L.adjacent a),h.black]
      have wd : P.part (L.nbr d) = true := by simp [P.cross _ _ (L.adjacent d),h.black]
      rw [splice,anchorPotential,anchorPotential,band v hv]
      by_cases vb : v = b
      · subst v; simp [ab.symm,db.symm,signed,h.black]
      by_cases va : v = L.nbr a
      · subst v; simp [ab,ade,signed,wa,sub_eq_add_neg]
      by_cases vd : v = L.nbr d
      · subst v; simp [db,ade.symm,signed,wd,sub_eq_add_neg]
      simp [vb,va,vd]
    have thirdBase := (third_base_levels P r L k h).2
    have baseValue : splice P F b (L.nbr a) (L.nbr d) (L.nbr k) = (level P r b : ℚ)-1 := by
      let e := undirected (dartOf G (L.adjacent k))
      have eEnds : e.val.val = edge b (L.nbr k) := edge_pair _
      have off {l : Fin 3} (kl : k ≠ l) : ¬atVertex (L.nbr l) e := by
        have nb : L.nbr l ≠ b := (unequal G (dartOf G (L.adjacent l))).symm
        have nl : L.nbr l ≠ L.nbr k := fun eq => kl (L.nbrs eq).symm
        unfold atVertex src dst
        rw [eEnds]
        unfold edge
        split <;> simp [nb,nb.symm,nl,nl.symm]
      have one := base e (dart_incident (dartOf G (L.adjacent k))).1 (off ka) (off kd)
      have c : P.part (L.nbr k) = true := by simp [P.cross _ _ (L.adjacent k),h.black]
      have loadEq : load P F e = F b - F (L.nbr k) := by
        unfold load src dst
        rw [eEnds]
        unfold edge
        split <;> simp [h.black,c]
      have atB : F b = (level P r b : ℚ) := band b bBand
      rw [loadEq,atB] at one
      rw [outside (by omega)]
      linarith
    refine ⟨⟨m,f,H,rep,bands,binH,fixed,?_,?_,?_⟩,
      .inl ⟨b,L.nbr a,L.nbr d,L.nbr k,h.incident,h.black,L.adjacent a,L.adjacent d,
        (fun eq => ad (L.nbrs eq)),bBand,aBand.trans bBand.symm,dBand.trans bBand.symm,
        L.adjacent k,thirdBase,baseValue,junction⟩,?_⟩
    · intro v hv
      exact (outside hv.ne).trans (low v (by omega))
    · intro v hv
      exact (outside hv.ne').trans (upper v hv.le)
    · intro v hv
      rw [junction v hv,initial,hv]
      split <;> constructor <;> linarith

    · intro s q cut e cross v hit atBand
      have lock (e : Edge G) (on : atVertex (L.nbr a) e ∨ atVertex (L.nbr d) e) (off : ¬atVertex b e) :
          s (left G e) = s (right G e) := by
        apply Classical.byContradiction
        intro diff
        obtain ⟨aV,dV⟩ := cut e diff
        have zero : load P (splice P F b (L.nbr a) (L.nbr d)) e = 0 := by simp [load,aV,dV]
        rw [splice_load,empty e on off,if_neg off,sub_zero] at zero
        rcases on with ha|hd
        · rw [if_pos ha] at zero; split at zero <;> norm_num at zero
        · rw [if_pos hd] at zero; split at zero <;> norm_num at zero
      obtain ⟨ob,ox,oy⟩ := no_cut_at_splice_path (L.adjacent a) (L.adjacent d) (fun e => ad (L.nbrs e)) lock e cross
      have off : ¬(v = b ∨ v = L.nbr a ∨ v = L.nbr d) := by
        rintro (rfl|rfl|rfl)
        · exact ob hit
        · exact ox hit
        · exact oy hit
      rw [junction v atBand,if_neg off,sub_zero]

/-- At an actual two-thirds stop whose upstairs strands reach integer peaks,
the three vacancy transfers and the central triangle fill give unit occupancy
at every face and the exact target cardinality. -/
theorem two_thirds_from_strands_with_traced_bands {u s : Face G} {b w : Fin n} (h : Branch330.TwoThirds P r u b w s)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {i j p t : Face G} (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val)
    (bj : b ∈ j.val) (wj : w ∈ j.val) (a : Strand P r i (corner p)) (d : Strand P r j (corner t)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      (∀ e : Edge G, atVertex b e → load P f e = 1) ∧ TracedCommonBands P r u i j f ∧
      ∃ c : Face G → ZMod 3, (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧ CommonPeakSplit P r u i j c f := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨cp,p0⟩ := a.endpoint P r c proper
  obtain ⟨ct,t0⟩ := d.endpoint P r c proper
  have iu : i ≠ u := fun e => h.outside (e ▸ wi)
  have ju : j ≠ u := fun e => h.outside (e ▸ wj)
  have ci : c i ≠ c u := fun e => iu (around_distinct G c proper bi h.fan.2.1 e)
  have cj : c j ≠ c u := fun e => ju (around_distinct G c proper bj h.fan.2.1 e)
  have cij : c i ≠ c j := fun e => ij (around_distinct G c proper bi bj e)
  have cr := fan_root_color P r c proper h.fan
  have rp : r ≠ p := fun e => ci (cp.symm.trans ((congrArg c e).symm.trans cr.symm))
  have rt : r ≠ t := fun e => cj (ct.symm.trans ((congrArg c e).symm.trans cr.symm))
  have pt : p ≠ t := fun e => cij (cp.symm.trans ((congrArg c e).trans ct))
  obtain ⟨k,f,rep⟩ := Branch330.root_to_two_thirds P r h
  obtain ⟨F,bin,cost,bottom,lower,occ,H,bands,binH,fixed,upper⟩ := three_transfers_with_bands P r c proper rep
    (h.fan.2.2 i bi iu) (h.fan.2.2 j bj ju) a d cij
  have old := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.2
  have sizes := balanced_sizes part ac bc cc qa qb qc
  have balance := three_holes P r rp rt pt p0 t0 none (old.trans sizes.2.2.symm)
  have filled (g : Face G) : occupancyQ P F g + (if b ∈ g.val then 1 else 0) = 1 := by
    rw [occ,balance g]
    by_cases bg : b ∈ g.val
    · rcases triangle_faces h.fan.2.1 bi bj iu.symm ju.symm ij bg with e|e|e <;>
        subst g <;> simp [h.fan.2.1,bi,bj,iu,ju,ij,Ne.symm iu,Ne.symm ju,Ne.symm ij]
    · have gu : g ≠ u := fun e => bg (e ▸ h.fan.2.1)
      have gi : g ≠ i := fun e => bg (e ▸ bi)
      have gj : g ≠ j := fun e => bg (e ▸ bj)
      simp [gu,gi,gj,bg]
  have empty := zero_star_of_holes P F bin (b := b) (fun g bg => by simpa [bg] using filled g)
  obtain ⟨newBin,nc⟩ := fill_triangle P F bin b empty
  have full (e : Edge G) (be : atVertex b e) : load P (anchorPotential P F b) e = 1 := by
    simp [anchor_load,be,empty e be]
  have peakSplit : CommonPeakSplit P r u i j c (anchorPotential P F b) := by
    refine ⟨p,t,height P r (center w),?_,?_,?_,?_,two_thirds_integer_peaks_split P r h ij bi wi bj wj a d⟩
    · obtain ⟨_,k,_,hu,hw⟩ := Branch330.two_thirds_trace P r h
      omega
    · rintro ⟨v,lv,lowered⟩
      rw [anchorPotential,bottom v lv] at lowered
      by_cases e : v = b
      · subst v; simp [signed,h.fan.1] at lowered; linarith
      · simp [e] at lowered; linarith
    · intro g ar gc
      exact unique_arity_zero_of_classColor P r part ac bc cc qa qb qc ra sq none (gc.trans cp.symm) ar p0
    · intro g ar gc
      exact unique_arity_zero_of_classColor P r part ac bc cc qa qb qc ra sq none (gc.trans ct.symm) ar t0
  refine ⟨anchorPotential P F b,newBin,?_,fun g => (anchor_occupancy P F b g).trans (filled g),full,?_,c,proper,cij,
    (fun e => ci (e.trans cr.symm)), (fun e => cj (e.trans cr.symm)),peakSplit⟩
  · rw [nc,cost,initial_support]; exact old
  · let d := height P r (corner u)/6
    have lb : level P r b = d := by
      have hi := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
      have rad := height_of_radius P r h.fan.2.1
      have md := height_mod P r (corner u)
      simp [phase,h.fan.1] at rad md
      unfold d level
      omega
    have junction (v : Fin n) (hv : level P r v = d) :
        anchorPotential P F b v = initial P r v + if v = b then 1 else 0 := by
      rw [anchorPotential,bottom v hv]
      by_cases eq : v = b
      · subst v; simp [signed,h.fan.1]
      · simp [eq]
    refine ⟨⟨k,f,H,rep,bands,binH,fixed,?_,?_,?_⟩,.inr ⟨b,w,s,h,h.fan.1,lb,full,junction⟩,?_⟩
    · intro v hv
      have ne : v ≠ b := by rintro rfl; omega
      have rise := h.fan.2.2 i bi iu
      simpa [anchorPotential,ne] using lower v (by omega)
    · intro v hv
      have ne : v ≠ b := by rintro rfl; omega
      simpa [anchorPotential,ne] using upper v hv.le
    · intro v hv
      rw [anchorPotential,bottom v hv,initial,hv]
      by_cases ne : v = b
      · simp [ne,signed,h.fan.1]; linarith
      · simp [ne]

    · intro s q cut e cross v hit atBand
      have no : v ≠ b := by
        rintro rfl
        have one := full e hit
        obtain ⟨a,d⟩ := cut e cross
        simp [load,a,d] at one
      rw [junction v atBand,if_neg no,add_zero]

#print axioms third_from_strands_with_traced_bands
#print axioms two_thirds_from_strands_with_traced_bands
end HeZhang.FacialMap.Sphere.Branch222
