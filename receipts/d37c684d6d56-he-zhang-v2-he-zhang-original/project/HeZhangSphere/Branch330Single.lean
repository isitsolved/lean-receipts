import HeZhangSphere.Branch330Terminals
import HeZhangSphere.Branch330Split
import HeZhangSphere.Branch330Triangle

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

theorem unique_fractional_peak {w : Fin n} (single : ∀ v : Fin n, Critical P r (center v) → v = w)
    {y v : Fin n} (py : CenterPeak P r y) (peak : CenterPeak P r v) : y = v := by
  classical
  by_contra ne
  have cnt := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  have left := Finset.card_le_card (show {y,v} ⊆ Finset.univ.filter (fun x : Fin n => decide (CenterPeak P r x)) by
    intro x hx; rcases Finset.mem_insert.mp hx with eq|eq
    · simp [eq,py]
    · have := Finset.mem_singleton.mp eq; simp [this,peak])
  have right := Finset.card_le_card (show Finset.univ.filter (fun x : Fin n => decide (Critical P r (center x))) ⊆ {w} by
    intro x hx; simpa using single x (by simpa using hx))
  simp [ne] at left right cnt
  omega

theorem fill_at_tip {u g p : Face G} {b : Fin n} {k f} (rep : Branch411.Repaired P r k u f)
    (arm : Strand P r g (corner p)) (rise : height P r (corner g) = height P r (corner u)+6)
    (bu : b ∈ u.val) (bg : b ∈ g.val) (source : classColor A B u = classColor A B r)
    (diff : classColor A B g ≠ classColor A B u) (ur : u ≠ r) (stopped : EndedRay P r (height P r (corner u)/6))
    (sourceAll : ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c u = c r)
    (arU : arity P r u = if u = r then 0 else 1) :
    ∃ (p c : Face G) (f : Fin n → ℚ), p.val ∈ B ∧ c.val ∈ C ∧ b ∈ c.val ∧ arity P r p = 0 ∧
      Binary P f ∧ (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex b e → load P f e = 1) ∧
      FractionalBands P r b f ∧ AnchorFirstInward P r b f ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = c then 1 else 0) := by
  classical
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have ep := arm.endpoint P r col proper
  have ucol : col u = 0 := source.trans (by simp [classColor,ra])
  have gpu : p ≠ u := fun eq => diff (ep.1.symm.trans (congrArg col eq))
  have nA : p.val ∉ A := fun pA => diff (ep.1.symm.trans ((by simp [col,classColor,pA] : col p = 0).trans ucol.symm))
  have noC : p.val ∉ C := by
    intro pm
    apply List.count_eq_zero.mp (exact_profile P r part ac bc cc qa qb qc ra sq).1
    exact List.mem_map.mpr ⟨_,pm,by simpa [valence,List.mem_toFinset.mp p.property] using ep.2⟩
  have pb : p.val ∈ B := by simpa [nA,noC] using part.mem_iff.mpr (List.mem_toFinset.mp p.property)
  have arG : arity P r g = if g = p then 0 else 1 := by
    by_cases gp : g = p
    · subst g; simpa using ep.2
    rw [if_neg gp]
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at rise; omega
    have ub : ¬2 ≤ arity P r g := fun hi => diff ((saddle_root_color P r col proper hi).trans source.symm)
    have nz : arity P r g ≠ 0 := by
      intro zero
      have move : ∃ x, HighWedge P r g x := by
        generalize eq : corner p = t at arm
        cases arm with
        | peak _ => exact False.elim (gp (Site.corner.inj eq).symm)
        | blackEnd | whiteEnd => cases eq
        | extend a _ => exact ⟨_,a.start⟩
      obtain ⟨x,xh⟩ := move
      exact Nat.lt_asymm xh.high (zero_arity_centers P r gr zero _ xh.onFace)
    omega
  have color (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) : c g ≠ c r := by
    intro eq
    have gu := around_distinct G c proper bg bu (eq.trans (sourceAll c proper).symm)
    rw [gu] at rise
    omega
  obtain ⟨F,unit,cost,full,bands,first,occ⟩ := fill_entrance P r rep arm rise bu bg gpu ur stopped color arU arG
  have init : supp P (initial P r) = Finset.univ.filter (selected P r) := by
    ext e; change (e ∈ Finset.univ.filter (fun e => 0 < load P (fun x => (level P r x : ℚ)) e)) ↔ _
    by_cases h : selected P r e <;> simp [height_load,h]
  have cx : b ∈ C.flatten := cc.mem_iff.mpr (List.mem_finRange _)
  obtain ⟨v,cv,xv⟩ := List.mem_flatten.mp cx
  let c : Face G := ⟨v,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [cv]))⟩
  have ccol : c.val ∈ C := cv
  have bc' : b ∈ c.val := xv
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have notA : c.val ∉ A := fun a => nd.2.2 _ (List.mem_append_left _ a) _ ccol rfl
  have notB : c.val ∉ B := fun a => nd.2.2 _ (List.mem_append_right _ a) _ ccol rfl
  have colorC : col c = 2 := by simp [col,classColor,notA,notB]
  have cu : c ≠ u := fun e => (by decide : (2 : ZMod 3) ≠ 0) (colorC.symm.trans ((congrArg col e).trans ucol))
  have colorG : col g = 1 := ep.1.symm.trans (by simp [col,classColor,pb,nA])
  have gc : g ≠ c := fun e => (by decide : (1 : ZMod 3) ≠ 2) (colorG.symm.trans ((congrArg col e).trans colorC))
  have gu : g ≠ u := fun e => diff (congrArg col e)
  refine ⟨p,c,F,pb,ccol,bc',ep.2,unit,?_,full,bands,first,?_⟩
  · rw [cost,init]; exact (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  · intro q
    rw [occ]
    have contains : b ∈ q.val ↔ q = u ∨ q = g ∨ q = c := by
      constructor
      · exact triangle_faces bu bg bc' gu.symm cu.symm gc
      · rintro (rfl|rfl|rfl)
        · exact bu
        · exact bg
        · exact bc'
    by_cases a : q = u
    · subst q; simp [bu,Ne.symm gu,Ne.symm cu]
    by_cases d : q = g
    · subst q; simp [bg,gu,gc]
    by_cases i : q = c <;> simp [contains,a,d,i,cu,Ne.symm gc,bc']

theorem two_thirds_tip_fill {u s g p : Face G} {b w : Fin n} (h : TwoThirds P r u b w s)
    (bg : b ∈ g.val) (wg : w ∈ g.val) (arm : Strand P r g (corner p)) :
    ∃ (p c : Face G) (f : Fin n → ℚ), p.val ∈ B ∧ c.val ∈ C ∧ b ∈ c.val ∧ arity P r p = 0 ∧
      Binary P f ∧ (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex b e → load P f e = 1) ∧
      FractionalBands P r b f ∧ AnchorFirstInward P r b f ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = c then 1 else 0) := by
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have gu : g ≠ u := fun eq => h.outside (eq ▸ wg)
  have source := fan_root_color P r col proper h.fan
  have diff : col g ≠ col u := fun eq => gu (around_distinct G col proper bg h.fan.2.1 eq)
  have arU : arity P r u = if u = r then 0 else 1 := by
    by_cases ur : u = r
    · subst u; simp [arity,lows,below,root_height]
    rw [if_neg ur]
    have ub : ¬2 ≤ arity P r u := fun hi => saddle_ends_arm P r hi b h.fan
    have nz : arity P r u ≠ 0 := fun z => Nat.lt_asymm (fan_black_high P r h.fan b h.fan.2.1 h.fan.1)
      (zero_arity_centers P r ur z _ h.fan.2.1)
    omega
  obtain ⟨k,f,rep⟩ := root_to_two_thirds P r h
  exact fill_at_tip P r part ac bc cc qa qb qc ra sq rep arm (h.fan.2.2 g bg gu)
    h.fan.2.1 bg source diff (h.corner_ne_root P r) (h.ended_ray P r) (fun c proper => fan_root_color P r c proper h.fan) arU

/-- With just one fractional saddle of residue two, the actual B strand
lands at its integer peak. Transporting the two vacancies and filling the
triangle gives exactly the branch budget, even in the mixed integer case. -/
theorem single_two_thirds_arm {u s : Face G} {b w : Fin n} (h : TwoThirds P r u b w s)
    (single : ∀ v : Fin n, Critical P r (center v) → v = w) :
    ∃ g p : Face G, b ∈ g.val ∧ w ∈ g.val ∧ Strand P r g (corner p) := by
  classical
  obtain ⟨c,v,ccol,bc',wc,path,peak⟩ := two_thirds_fractional_end P r part ac bc cc qa qb qc ra sq h
  obtain ⟨i,j,ij,bi,wi,bj,wj,si,sj⟩ := two_thirds_strands P r h
  have other : ∃ g : Face G, g ≠ c ∧ b ∈ g.val ∧ w ∈ g.val ∧ ∃ z, Strand P r g z := by
    by_cases eq : i = c
    · exact ⟨j,eq ▸ Ne.symm ij,bj,wj,sj⟩
    · exact ⟨i,eq,bi,wi,si⟩
  obtain ⟨g,gc,bg,wg,z,arm⟩ := other
  have uniq (y : Fin n) (py : CenterPeak P r y) := unique_fractional_peak P r part ac bc cc qa qb qc ra sq single py peak
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have ep := arm.endpoint P r col proper
  cases z with
  | center y =>
    exact False.elim (two_thirds_distinct P r h gc bg wg bc' wc arm path (congrArg center (uniq y ep)))
  | corner p => exact ⟨g,p,bg,wg,arm⟩

theorem single_two_thirds_fill {u s : Face G} {b w : Fin n} (h : TwoThirds P r u b w s)
    (single : ∀ v : Fin n, Critical P r (center v) → v = w) :
    ∃ (p c : Face G) (f : Fin n → ℚ), p.val ∈ B ∧ c.val ∈ C ∧ b ∈ c.val ∧ arity P r p = 0 ∧
      Binary P f ∧ (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex b e → load P f e = 1) ∧
      FractionalBands P r b f ∧ AnchorFirstInward P r b f ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = c then 1 else 0) := by
  obtain ⟨g,p,bg,wg,arm⟩ := single_two_thirds_arm P r part ac bc cc qa qb qc ra sq h single
  exact two_thirds_tip_fill P r part ac bc cc qa qb qc ra sq h bg wg arm


end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.single_two_thirds_fill
