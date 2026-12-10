import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Disk
open Fold Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

/-- If both C rim faces on a four-cut have two inside vertices, remove
its four inside gates. The resulting four-cut avoids C. When squares
are separated, the reduced shore still has more than four vertices. -/
theorem switch_thin_color {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (separate : ¬AdjacentSquares G) (big : 4 < (vertices R).card)
    (thin : ∀ f ∈ inClass C (mixedFaces G R), sectors R f = 2) :
    ∃ T : Fin n → Bool, boundaryLength (G := G) T = 4 ∧ avoidsClass (G := G) T C ∧
      4 < (vertices T).card ∧ (vertices T).card < (vertices R).card ∧
      vertices (fun v => !R v) ⊆ vertices (fun v => !T v) := by
  classical
  have swap : (A ++ C ++ B).Perm (A ++ B ++ C) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A
  have rot : (C ++ A ++ B).Perm (A ++ B ++ C) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := A ++ B))
  obtain ⟨M,mPair,mAlt⟩ := bc_matching part ac bc cc
  obtain ⟨N,nPair,nAlt⟩ := color_pair_matching (swap.trans part) ac cc bc
  obtain ⟨K,kPair,kAlt⟩ := color_pair_matching part ac bc cc
  let D := leaves M R
  let T (v : Fin n) := R v && decide (v ∉ D)
  have dcard : D.card = 4 := (leaves_count avoid part ac mPair).trans four
  have dr {v : Fin n} (mem : v ∈ D) : R v = true := (Finset.mem_filter.mp mem).2.1
  have tt (v : Fin n) : T v = true ↔ R v = true ∧ v ∉ D := by simp [T]
  have tr {v : Fin n} (mem : T v = true) : R v = true := (tt _).mp mem |>.1
  have stay {v : Fin n} : R (K.mate v) = R v := by
    obtain ⟨l,la,t⟩ := (kPair v).1
    let f : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
    exact pure_same (avoided_pure (f := f) avoid la) (touch_ends t).2 (touch_ends t).1
  have nstay {v : Fin n} : R (N.mate v) = R v := by
    obtain ⟨l,la,t⟩ := (nPair v).1
    let f : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
    exact pure_same (avoided_pure (f := f) avoid la) (touch_ends t).2 (touch_ends t).1
  have inThin {f : Face G} (fc : f.val ∈ C) (sz : sectors R f = 2)
      {v : Fin n} (vf : v ∈ f.val) (rv : R v = true) : v ∈ D := by
    have nm := alternating_closed (nAlt _ (List.mem_append_right A fc)) vf
    have mm := alternating_closed (mAlt _ (List.mem_append_right B fc)) vf
    have nne : N.mate v ≠ v := fun eq => (G.simple v).2 (by simpa only [eq] using N.adjacent v)
    have mne : M.mate v ≠ v := fun eq => (G.simple v).2 (by simpa only [eq] using M.adjacent v)
    have other : N.mate v ≠ M.mate v := fun eq =>
      triple_impossible part ⟨eq ▸ (nPair v).1,(mPair v).1,(mPair v).2⟩
    have rm : R (M.mate v) = false := by
      cases h : R (M.mate v)
      · rfl
      · have sub : ({v,N.mate v,M.mate v} : Finset (Fin n)) ⊆ f.val.toFinset.filter (fun v => R v) := by
          intro w hw
          rcases (show w = v ∨ w = N.mate v ∨ w = M.mate v by simpa using hw) with rfl|rfl|rfl
          · simp [vf,rv]
          · simp [nm,nstay,rv]
          · simp [mm,h]
        have bound := Finset.card_le_card sub
        change _ ≤ sectors R f at bound
        simp [nne.symm,mne.symm,other,sz] at bound
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rv,rm⟩
  have flat (f : Face G) (fc : f.val ∈ C) (v) (vf : v ∈ f.val) (w) (wf : w ∈ f.val) : T v = T w := by
    by_cases mix : f ∈ mixedFaces G R
    · have sz := thin f (Finset.mem_filter.mpr ⟨mix,fc⟩)
      have out (u) (uf : u ∈ f.val) : T u = false :=
        Bool.eq_false_iff.mpr (fun eq => (tt u).mp eq |>.2 (inThin fc sz uf (tr eq)))
      rw [out v vf,out w wf]
    · have off (u) (uf : u ∈ f.val) : u ∉ D := by
        intro mem
        have hm := alternating_closed (mAlt _ (List.mem_append_right B fc)) uf
        have eq := pure_same mix hm uf
        rw [(Finset.mem_filter.mp mem).2.2,dr mem] at eq
        contradiction
      have eq := pure_same mix vf wf
      simp [T,off v vf,off w wf,eq]
  have tAvoid := avoid_of_uniform flat
  have parts : vertices R = vertices T ∪ D := by
    ext v
    simp only [vertices,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,tt]
    constructor
    · exact fun rv => (em (v ∈ D)).elim Or.inr (fun nd => Or.inl ⟨rv,nd⟩)
    · exact fun h => h.elim And.left dr
  have dj : Disjoint (vertices T) D :=
    Finset.disjoint_left.mpr (fun _ hv hd => ((tt _).mp (Finset.mem_filter.mp hv).2).2 hd)
  have sz : (vertices R).card = (vertices T).card + 4 := by rw [parts,Finset.card_union_of_disjoint dj,dcard]
  have incl : (leaves K T).image K.mate ⊆ D := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨tu,tv⟩ := (Finset.mem_filter.mp hu).2
    have rv : R (K.mate u) = true := stay.trans (tr tu)
    by_contra hn
    have pos := (tt _).mpr ⟨rv,hn⟩
    simp [pos] at tv
  have counts := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ (Function.Involutive.injective K.invol),
    leaves_count tAvoid (rot.trans part) cc kPair,dcard] at counts
  have tFour : boundaryLength (G := G) T = 4 := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (vertices T).card by omega)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    have no : T u = false := Bool.eq_false_iff.mpr (fun h => ((tt _).mp h).2 hu)
    have lb := at_least_three_crossings (G := G) T ⟨v,(Finset.mem_filter.mp hv).2⟩ ⟨u,no⟩
    have evenR := cubic_shore_count (G := G) R
    have evenT := cubic_shore_count (G := G) T
    omega
  have large : 4 < (vertices T).card := by
    by_contra! small
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (vertices T).card by omega)
    obtain ⟨t,tc,vt⟩ := class_owner (rot.trans part) cc v
    have sub : t.val.toFinset ⊆ vertices T := fun w hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(flat t tc w (List.mem_toFinset.mp hm) v vt).trans (Finset.mem_filter.mp hv).2⟩
    have nd := (G.facial _ (List.mem_toFinset.mp t.property)).1
    have le := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at le
    have lens := (G.facial _ (List.mem_toFinset.mp t.property)).2
    have ts : t.val.length = 4 := by omega
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd,ts]; exact small)
    have all : (leaves K T).image K.mate = D := Finset.eq_of_subset_of_card_le incl (by
      rw [Finset.card_image_of_injective _ (Function.Involutive.injective K.invol),
        leaves_count tAvoid (rot.trans part) cc kPair,tFour,dcard])
    have dest {u} (hd : u ∈ D) : K.mate u ∈ t.val := by
      rw [←all] at hd
      obtain ⟨w,hw,eq'⟩ := Finset.mem_image.mp hd
      have wt : w ∈ vertices T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2.1⟩
      rw [←eq] at wt
      rw [←eq',K.invol]
      exact List.mem_toFinset.mp wt
    obtain ⟨_,twoC,_⟩ := two_each_four four avoid part bc cc
    obtain ⟨g,gc⟩ := Finset.card_pos.mp (show 0 < (inClass C (mixedFaces G R)).card by omega)
    have cg := (Finset.mem_filter.mp gc).2
    obtain ⟨d,dg,rx,_⟩ := mixed_iff_exit.mp (Finset.mem_filter.mp gc).1
    let x := d.1
    let y := N.mate x
    have xg : x ∈ g.val := (dart_ends dg).1
    have yg : y ∈ g.val := alternating_closed (nAlt _ (List.mem_append_right A cg)) xg
    have ry : R y = true := nstay.trans rx
    have xt := dest (inThin cg (thin g gc) xg rx)
    have yt := dest (inThin cg (thin g gc) yg ry)
    have tg : g ≠ t := fun h => by
      have mem : x ∈ vertices T := sub (List.mem_toFinset.mpr (h ▸ xg))
      exact ((tt _).mp (Finset.mem_filter.mp mem).2).2 (inThin cg (thin g gc) xg rx)
    obtain ⟨a,aa,hit⟩ := (nPair x).1
    let q : Face G := ⟨a,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [aa]))⟩
    have xq : x ∈ q.val := (touch_ends hit).1
    have yq : y ∈ q.val := (touch_ends hit).2
    have neq : q ≠ t := by
      intro h
      have nd := part.nodup_iff.mpr (faces_nodup G)
      exact (List.pairwise_append.mp nd).2.2 _ (List.mem_append_left _ aa) _ tc (congrArg Subtype.val h)
    have xk := alternating_closed (kAlt _ (List.mem_append_left B aa)) xq
    have yk := alternating_closed (kAlt _ (List.mem_append_left B aa)) yq
    have xy : x ≠ y := unequal G (dartOf G (N.adjacent x))
    have ne' : K.mate x ≠ K.mate y := fun h => xy (Function.Involutive.injective K.invol h)
    have edge := (two_common_touch neq ne' xk xt yk yt).2
    apply separate
    apply contacts_force_adjacent_squares (rot.trans part) cc kAlt cg tc tg ts xt yt
      (touch_adj (List.mem_toFinset.mp t.property) edge)
    · simpa only [K.invol] using xg
    · simpa only [K.invol] using yg
  refine ⟨T,tFour,tAvoid,large,by omega,?_⟩
  intro v hv
  have rv : R v = false := by simpa [vertices] using hv
  simp [vertices,T,rv]

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.switch_thin_color
