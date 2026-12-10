import HeZhangSphere.Branch330IntegerLargeCapLowCharge
import HeZhangSphere.Parallel330IntegerBelt

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222 Seam
open private height_level_high_iff stable_component_rim from HeZhangSphere.Branch330IntegerLowCharge
open private other_than_two_incident from HeZhangSphere.Branch330IntegerLargeCapPairCharge
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem full_ear_of_low_wedge {q : Face G} {h : ℕ}
    (qH : height P r (corner q) = 6*h) {v : Fin n} (wedge : LowWedge P r q v) :
    FullEar P r h v := by
  have white := wedge.2.1
  have vLow := wedge.2.2.1
  have vrad := height_of_radius P r wedge.1
  simp [phase,white,qH] at vrad
  refine ⟨white,by omega,?_⟩
  intro g vg
  obtain ⟨b,qtouch,gtouch⟩ := common_edge_at_vertex
    (List.mem_toFinset.mp q.property) (List.mem_toFinset.mp g.property) wedge.1 vg
  have black : P.part b = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) qtouch),white]
  have qr := height_of_radius P r (touch_ends qtouch).2
  have gr := height_of_radius P r (touch_ends gtouch).2
  have vr := height_of_radius P r vg
  have bh := wedge.2.2.2 b qtouch
  simp [phase,black,white,qH] at qr gr vr
  omega

/-- The baseline of the last incoming band, with its cutoff faces
removed and the small peak omitted, has high charge at most `-2`.
Its pure vertices are exactly the original primal B component. -/
theorem PureIntegerCapped.last_lower_B_cap_charge {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (aFalse : s d.peaks.aPeak = false) :
    charge P (fun g => decide (6*(i.val+1) < height P r (corner g) ∧ s g = true)) true ≤ -2 := by
  classical
  let h := i.val+2
  let H := height P r (corner t)
  let D (z : Site G) := H < height P r z
  let S (g : Face G) := decide (6*(i.val+1) < height P r (corner g) ∧ s g = true)
  have HH : H = 6*h := last.symm
  have tH : height P r (corner t) = 6*h := HH
  have convert (v : Fin n) : D (center v) ↔ h ≤ level P r v := by
    unfold D
    rw [HH]
    exact height_level_high_iff P r h v
  obtain ⟨_,_,tTrue,_,aShore,bShore⟩ :=
    p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf last outT outH
  have bAbove : 6*h < height P r (corner d.peaks.bPeak) := HH ▸ d.peaks.bAbove
  have pp := (G.facial _ (List.mem_toFinset.mp d.peaks.bPeak.property)).2
  obtain ⟨o,op⟩ := List.exists_mem_of_length_pos (l := d.peaks.bPeak.val) (by omega)
  let R := highComponent P r h o
  have oHi : D (center o) := (convert o).mpr (stable_component_rim P r bAbove op)
  have rIff (v : Fin n) : R v = true ↔ Via D (center v) (corner d.peaks.bPeak) := by
    constructor
    · intro hit
      obtain ⟨hi,walk⟩ := (highComponent_iff P r).mp hit
      have lift {x y : Fin n} (walk : PrimalPath (G := G) (fun v => h ≤ level P r v) x y) :
          Relation.ReflTransGen (fun u v => Spoke u v ∧ D u ∧ D v) (center x) (center y) := by
        induction walk with
        | refl => exact .refl
        | tail _ step ih => exact ih.tail ⟨Spoke.across step.1,
            (convert _).mpr step.2.1,(convert _).mpr step.2.2⟩
      have oToV : Via D (center o) (center v) := ⟨oHi,lift walk⟩
      exact ⟨(convert v).mpr hi, (via_symm oToV).2.tail ⟨Spoke.back op,oHi,d.peaks.bAbove⟩⟩
    · intro path
      have toO : Via D (center v) (center o) := ⟨path.1,path.2.tail ⟨Spoke.out op,d.peaks.bAbove,oHi⟩⟩
      have walk := center_projection (via_symm toO) (fun g gh v vg =>
        (convert v).mpr (stable_component_rim P r (HH ▸ gh) vg))
      exact (highComponent_iff P r).mpr ⟨(convert v).mp path.1,walk.mono (fun _ _ e =>
        ⟨e.1,(convert _).mp e.2.1,(convert _).mp e.2.2⟩)⟩
  obtain ⟨x,y,xy,wx,wy,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have ex := full_ear_of_low_wedge (P := P) (r := r) tH wx
  have ey := full_ear_of_low_wedge (P := P) (r := r) tH wy
  obtain ⟨d0,b,w,mv,first⟩ := d.first
  have actual := (mv.band P r).1
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have bMoved : d.f b ≠ initial P r b := by rw [first b actual]; simp [bw]
  have bToA := d.changed_in_A_component part ac bc cc qa qb qc ra sq saddle none bMoved
  have lowEarNotPure (v : Fin n) (ear : FullEar P r h v) : ¬Strict S true v := by
    intro pure
    have identity : v = x ∨ v = y := by
      by_contra! ne
      have many (v : Fin n) (hv : FullEar P r h v) : v ∈ fullEars P r h := (mem_fullEars P r).mpr hv
      have sub : ({x,y,v} : Finset (Fin n)) ⊆ fullEars P r h := by
        intro k mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl
        · exact many _ ex
        · exact many _ ey
        · exact many _ ear
      have bound := Finset.card_le_card sub
      have le := fullEars_card_le_two P r sq (show 0 < h by unfold h; omega)
      simp [xy,ne.1.symm,ne.2.symm] at bound
      omega
    have tm := List.mem_toFinset.mp t.property
    obtain ⟨a,c,ac',ba,bc'⟩ := two_neighbors tm mv.start.onFace
    have identify {u : Fin n} (bu : Touch t.val b u) : u = x ∨ u = y := by
      have white : P.part u = true := by simp [P.cross _ _ (touch_adj tm bu),mv.start.black]
      exact double_integer_low_white P r sq xy wx wy (touch_ends bu).2 white (mv.start.low _ bu)
    have vb : Touch t.val b v := by
      rcases identify ba with ax|ay <;> rcases identify bc' with cx|cy
      · exact (ac' (ax.trans cx.symm)).elim
      · exact identity.elim (fun e => (e.trans ax.symm) ▸ ba) (fun e => (e.trans cy.symm) ▸ bc')
      · exact identity.elim (fun e => (e.trans cx.symm) ▸ bc') (fun e => (e.trans ay.symm) ▸ ba)
      · exact (ac' (ay.trans cy.symm)).elim
    obtain ⟨q,z,qz,bq,vq,bz,vz⟩ := edge_faces (touch_adj tm vb)
    obtain ⟨g,gt,bg,vg⟩ : ∃ g : Face G, g ≠ t ∧ b ∈ g.val ∧ v ∈ g.val := by
      by_cases qt : q = t
      · exact ⟨z,fun e => qz (qt.trans e.symm),bz,vz⟩
      · exact ⟨q,qt,bq,vq⟩
    have gH : height P r (corner g) = height P r (corner t) := (ear.2.2 g vg).trans tH.symm
    have gA := (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
      closed ct cf last outT outH gH gt bg).1 bToA
    have keep := (of_decide_eq_true (pure g vg)).2
    rw [gA,aFalse] at keep
    contradiction
  have pureIff (v : Fin n) : Strict S true v ↔ R v = true := by
    constructor
    · intro strict
      have vHi : h ≤ level P r v := by
        apply Classical.byContradiction
        intro off
        have low := Nat.lt_of_not_ge off
        cases co : P.part v
        · obtain ⟨q,vq,hq⟩ := black_has_low_corner P r co
          have qH := (of_decide_eq_true (strict q vq)).1
          have qm := height_mod P r (corner q)
          simp [phase] at qm
          unfold level at low
          change 6*(i.val+1) < height P r (corner q) at qH
          unfold h at low
          omega
        · have vm := height_mod P r (center v)
          simp [phase,co] at vm
          have upper : height P r (center v)+2 ≤ 6*h := by unfold level at low; omega
          have atH (q : Face G) (vq : v ∈ q.val) : height P r (corner q) = 6*h := by
            have qH := (of_decide_eq_true (strict q vq)).1
            have qm := height_mod P r (corner q)
            simp [phase] at qm
            have rad := height_of_radius P r vq
            simp [phase,co] at rad
            change 6*(i.val+1) < height P r (corner q) at qH
            unfold h at *
            omega
          obtain ⟨q,vq,_,_⟩ := other_than_two_incident (v := v) t t
          have rad := height_of_radius P r vq
          simp [phase,co,atH q vq] at rad
          have ear : FullEar P r h v := ⟨co,by omega,atH⟩
          exact lowEarNotPure v ear strict
      rcases d.peaks.cover (center v) ((convert v).mpr vHi) with vA|vB
      · obtain ⟨g,vg,gt,_⟩ := other_than_two_incident (v := v) t t
        have gH := (of_decide_eq_true (strict g vg)).1
        have gm := height_mod P r (corner g)
        simp [phase] at gm
        change 6*(i.val+1) < height P r (corner g) at gH
        have ge : height P r (corner t) ≤ height P r (corner g) := by omega
        have gFalse : s g = false := by
          rcases eq_or_lt_of_le ge with eq|up
          · exact ((p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
              closed ct cf last outT outH eq.symm gt vg).1 vA).trans aFalse
          · have gA : Via D (corner g) (corner d.peaks.aPeak) :=
              ⟨up,(Relation.ReflTransGen.single ⟨Spoke.out vg,up,vA.1⟩).trans vA.2⟩
            exact (aShore g gA).trans aFalse
        exact (Bool.false_ne_true (gFalse.symm.trans (of_decide_eq_true (strict g vg)).2)).elim
      · exact (rIff v).2 vB
    · intro hit g vg
      have vB := (rIff v).1 hit
      have hv := vB.1
      have gm := height_mod P r (corner g)
      simp [phase] at gm
      have rad := height_of_radius P r vg
      have ge : height P r (corner t) ≤ height P r (corner g) := by
        change height P r (corner t) < height P r (center v) at hv
        cases col : P.part v <;> simp [phase,col] at rad <;> omega
      apply decide_eq_true
      refine ⟨by omega,?_⟩
      rcases eq_or_lt_of_le ge with eq|up
      · by_cases gt : g = t
        · exact gt.symm ▸ tTrue
        · exact (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
            closed ct cf last outT outH eq.symm gt vg).2 vB
      · exact bShore g (d.peaks.bViaOfIncident P r vg up vB)
  have mass := component_mass P r h R (fun v h => ((highComponent_iff P r).mp h).1)
    (fun _ _ hv adj h => highComponent_of_step P r hv adj h)
  have width := high_component_width_ge_six P r (show 0 < h by unfold h; omega) bAbove op
    (no_three_of_330 part ac bc cc qa qb qc)
  have massEq : charge P S true = -(∑ v : Fin n, if R v then spin P v else 0) := by
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    cases rv : R v <;> cases col : P.part v <;> simp [pureIff,rv,spin,col]
  have widthI : (6 : ℤ) ≤ (boundaryLength (G := G) R : ℤ) := by exact_mod_cast width
  have trip : -3 * charge P S true = (boundaryLength (G := G) R : ℤ) := by
    rw [massEq]
    linarith
  change charge P S true ≤ -2
  omega

private theorem insert_kept_at_cutoff {h : ℕ} {s : Face G → Bool} (kept : Finset (Face G))
    (atHeight : ∀ g ∈ kept, height P r (corner g) = 6*h)
    (low : ∀ g, height P r (corner g) < 6*h → s g = false)
    (shape : ∀ g, height P r (corner g) = 6*h → (s g = true ↔ g ∈ kept)) :
    s = fun g => decide (g ∈ kept ∨ (6*h < height P r (corner g) ∧ s g = true)) := by
  classical
  funext g
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  rcases lt_trichotomy (height P r (corner g)) (6*h) with lt|eq|gt
  · have no : g ∉ kept := fun mem => lt.ne (atHeight g mem)
    simp [low g lt,no,not_lt_of_ge lt.le]
  · simp [shape g eq,eq]
  · have no : g ∉ kept := fun mem => gt.ne (atHeight g mem).symm
    simp [no,gt]

/-- A singleton or a terminal C--A pair at the last incoming
band remains imbalanced whichever side contains the A peak. -/
theorem PureIntegerCapped.last_lower_short_suffix_negative {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (shape : (∃ a : Face G, height P r (corner a) = 6*(i.val+1) ∧
      ∀ g, height P r (corner g) = 6*(i.val+1) → (s g = true ↔ g = a)) ∨
      (∃ (a c : Face G) (e : Edge G), a.val ∈ A ∧ c.val ∈ C ∧
        height P r (corner a) = 6*(i.val+1) ∧ sides e = {a,c} ∧ selected P r e ∧
        ∀ g, height P r (corner g) = 6*(i.val+1) → (s g = true ↔ g = a ∨ g = c))) :
    charge P s true < 0 := by
  classical
  obtain ⟨_,_,_,low,_,_⟩ :=
    p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf last outT outH
  cases aSide : s d.peaks.aPeak
  · let h := i.val+1
    let S (g : Face G) := decide (6*h < height P r (corner g) ∧ s g = true)
    have high (g : Face G) (yes : S g = true) : 6*h < height P r (corner g) :=
      (of_decide_eq_true yes).1
    have bound : charge P S true ≤ -2 :=
      p.last_lower_B_cap_charge part ac bc cc qa qb qc ra sq saddle none closed ct cf last outT outH aSide
    have regular {g : Face G} (gh : height P r (corner g) = 6*h) : 0 < arity P r g := by
      apply Nat.pos_of_ne_zero
      intro zero
      rcases (d.peaks.vacancies g).1 zero with eq|eq|eq
      · rw [eq,root_height] at gh; unfold h at gh; omega
      · rw [eq] at gh; have := d.peaks.aAbove; unfold h at gh; omega
      · rw [eq] at gh; have := d.peaks.bAbove; unfold h at gh; omega
    rcases shape with ⟨a,ah,keep⟩|⟨a,c,e,aA,cC,ah,es,sel,keep⟩
    · have cut := insert_kept_at_cutoff (P := P) (r := r) ({a} : Finset (Face G))
        (fun g mem => (Finset.mem_singleton.mp mem).symm ▸ ah) low
        (fun g gh => by simpa using keep g gh)
      have estimate := add_single_corner_charge_le P r ah (regular ah) S high
      have same : s = fun g => decide (g = a ∨ S g = true) := by
        simpa only [Finset.mem_singleton,S,decide_eq_true_eq] using cut
      rw [same]
      omega
    · have aSide : a ∈ sides e := by rw [es]; simp
      have cSide : c ∈ sides e := by rw [es]; simp
      have ch := (selected_at_height P r sel cSide).trans ((selected_at_height P r sel aSide).symm.trans ah)
      have cut := insert_kept_at_cutoff (P := P) (r := r) ({a,c} : Finset (Face G))
        (fun g mem => ((Finset.mem_insert.mp mem).imp id Finset.mem_singleton.mp).elim
          (fun eq => eq.symm ▸ ah) (fun eq => eq.symm ▸ ch)) low
        (fun g gh => by simpa using keep g gh)
      have estimate := add_selected_CA_pair_charge_le P r part ac bc cc qa qb qc ra sq aA cC ah
        (regular ah) es sel S high
      have same : s = fun g => decide ((g = a ∨ g = c) ∨ S g = true) := by
        simpa only [Finset.mem_insert,Finset.mem_singleton,S,decide_eq_true_eq] using cut
      rw [same]
      omega
  · have high := p.last_lower_all_high_of_A_peak part ac bc cc qa qb qc ra sq saddle none
      closed ct cf last outT outH aSide
    exact pure_integer_short_lower_suffix_negative P r part ac bc cc qa qb qc ra sq sep saddle none
      (by omega : 0 < i.val+1) last.le low high shape

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_B_cap_charge
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_short_suffix_negative
