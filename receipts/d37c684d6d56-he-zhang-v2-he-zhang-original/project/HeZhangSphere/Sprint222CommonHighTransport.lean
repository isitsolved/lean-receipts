import HeZhangSphere.Branch222CommonUpper
import HeZhangSphere.Branch330Above

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330 Branch600
open scoped Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private structure BandMove (k : ℕ) where
  srcFace : Face G
  dstFace : Face G
  black : Fin n
  white : Fin n
  inward : Inward P r srcFace dstFace black white
  blackLevel : level P r black = k
  whiteLevel : level P r white = k

private theorem BandMove.srcHeight {k : ℕ} (m : BandMove P r k) :
    height P r (corner m.srcFace) = 6*k := by
  have eq := (m.inward.band P r).1
  have mod := height_mod P r (corner m.srcFace)
  have lev := m.blackLevel
  simp only [phase] at mod
  omega

private theorem BandMove.dstHeight {k : ℕ} (m : BandMove P r k) :
    height P r (corner m.dstFace) = 6*(k+1) := by
  have := m.srcHeight P r
  have := m.inward.rise
  omega

private noncomputable def bandChange {k : ℕ} (m : Option (BandMove P r k)) : Fin n → ℚ :=
  m.elim (initial P r) (fun a => inwardPotential (initial P r) a.black a.white)

private theorem choose_band_moves {f : Fin n → ℚ} (bands : InwardBands P r f) :
    ∃ moves : ∀ k, Option (BandMove P r k),
      ∀ k x, level P r x = k → f x = bandChange P r (moves k) x := by
  have one (k : ℕ) : ∃ m : Option (BandMove P r k),
      ∀ x, level P r x = k → f x = bandChange P r m x := by
    rcases bands k with fixed|⟨a,d,b,w,mv,lb,lw,values⟩
    · exact ⟨none,fixed⟩
    · exact ⟨some ⟨a,d,b,w,mv,lb,lw⟩,values⟩
  choose moves rep using one
  exact ⟨moves,rep⟩

private theorem bandChange_fixed {k : ℕ} (m : Option (BandMove P r k))
    {v : Fin n} (off : level P r v ≠ k) : bandChange P r m v = initial P r v := by
  cases m with
  | none => rfl
  | some a =>
    have nb : v ≠ a.black := fun e => off (e ▸ a.blackLevel)
    have nw : v ≠ a.white := fun e => off (e ▸ a.whiteLevel)
    simp [bandChange,inwardPotential,nb,nw]

private noncomputable def arrives {k : ℕ} (m : Option (BandMove P r k)) (g : Face G) : ℚ :=
  m.elim 0 (fun a => if g = a.dstFace then 1 else 0)

private noncomputable def departs {k : ℕ} (m : Option (BandMove P r k)) (g : Face G) : ℚ :=
  m.elim 0 (fun a => if g = a.srcFace then 1 else 0)

private theorem bandChange_occupancy {k : ℕ} (m : Option (BandMove P r k)) (g : Face G) :
    occupancyQ P (bandChange P r m) g =
      (arity P r g : ℚ) + arrives P r m g - departs P r m g := by
  cases m with
  | none => simp [bandChange,arrives,departs,initial_occ]
  | some a =>
    simpa [bandChange,arrives,departs,initial_occ] using a.inward.transfers P r (initial P r) g

private theorem level_at_corner {g : Face G} {v : Fin n} (vg : v ∈ g.val)
    {k : ℕ} (ht : height P r (corner g) = 6*(k+1)) :
    level P r v = k ∨ level P r v = k+1 := by
  have rad := height_of_radius P r vg
  cases co : P.part v <;> simp [phase,co,ht] at rad <;> unfold level <;> omega

private theorem occupancy_agrees {f g : Fin n → ℚ} {q : Face G}
    (same : ∀ v, v ∈ q.val → f v = g v) : occupancyQ P f q = occupancyQ P g q := by
  unfold occupancyQ
  congr 1
  apply List.map_congr_left
  intro v mem
  simp [signedValue,same v mem]

private theorem trace_occupancy {f : Fin n → ℚ} (moves : ∀ k, Option (BandMove P r k))
    (values : ∀ k x, level P r x = k → f x = bandChange P r (moves k) x)
    {g : Face G} {k : ℕ} (ht : height P r (corner g) = 6*(k+1)) :
    occupancyQ P f g = (arity P r g : ℚ) + arrives P r (moves k) g - departs P r (moves (k+1)) g := by
  have eq : occupancyQ P f g = occupancyQ P
      (combine (initial P r) (bandChange P r (moves k)) (bandChange P r (moves (k+1)))) g := by
    apply occupancy_agrees P
    intro v vg
    rcases level_at_corner P r vg ht with low|hi
    · rw [values k v low]
      simp [combine,bandChange_fixed P r (moves (k+1)) (by omega : level P r v ≠ k+1)]
    · rw [values (k+1) v hi]
      simp [combine,bandChange_fixed P r (moves k) (by omega : level P r v ≠ k)]
  have gone : departs P r (moves k) g = 0 := by
    cases tag : moves k with
    | none => simp [departs]
    | some a =>
      simp [departs,show g ≠ a.srcFace by
        intro h
        have := a.srcHeight P r
        rw [h] at ht
        omega]
  have prior : arrives P r (moves (k+1)) g = 0 := by
    cases tag : moves (k+1) with
    | none => simp [arrives]
    | some a =>
      simp [arrives,show g ≠ a.dstFace by
        intro h
        have := a.dstHeight P r
        rw [h] at ht
        omega]
  rw [eq,combine_occupancy,bandChange_occupancy,bandChange_occupancy,initial_occ,gone,prior]
  ring

private theorem history_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {f : Fin n → ℚ} {i : Face G} (uses : InwardUses P r i f)
    {k : ℕ} (m : BandMove P r k)
    (value : f m.black = bandChange P r (some m) m.black) : c m.srcFace = c i := by
  have ne : f m.black ≠ initial P r m.black := by
    have bw : m.black ≠ m.white := unequal G (dartOf G m.inward.across)
    simp [value,bandChange,inwardPotential,bw]
  obtain ⟨_,_,_,_,seen,color,which⟩ := uses c proper _ ne
  exact (inward_color_unique P r c proper m.inward seen (.inl rfl) which).trans color

private theorem next_move (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) {f g : Fin n → ℚ}
    (fc : InwardUses P r i f) (gc : InwardUses P r j g)
    (fMoves gMoves : ∀ k, Option (BandMove P r k))
    (fv : ∀ k x, level P r x = k → f x = bandChange P r (fMoves k) x)
    (gv : ∀ k x, level P r x = k → g x = bandChange P r (gMoves k) x)
    {k : ℕ} {m : BandMove P r k} (active : fMoves k = some m)
    (unit : occupancyQ P (combine (initial P r) f g) m.dstFace = 1) :
    arity P r m.dstFace = 0 ∨
      ∃ a : BandMove P r (k+1), fMoves (k+1) = some a ∧ a.srcFace = m.dstFace := by
  have cs := history_color P r c proper fc m (by simpa only [active] using fv k m.black m.blackLevel)
  have ct := (m.inward.same_color P r c proper).symm.trans cs
  have noOther : departs P r (gMoves (k+1)) m.dstFace = 0 := by
    cases tag : gMoves (k+1) with
    | none => simp [departs]
    | some a =>
      have ca := history_color P r c proper gc a (by simpa only [tag] using gv _ a.black a.blackLevel)
      have diff : m.dstFace ≠ a.srcFace := fun e => ij (ct.symm.trans ((congrArg c e).trans ca))
      simp [departs,diff]
  have nonneg : 0 ≤ arrives P r (gMoves k) m.dstFace := by
    cases gMoves k with
    | none => simp [arrives]
    | some a => by_cases h : m.dstFace = a.dstFace <;> simp [arrives,h]
  have occF := trace_occupancy P r fMoves fv (m.dstHeight P r)
  have occG := trace_occupancy P r gMoves gv (m.dstHeight P r)
  rw [combine_occupancy,occF,occG,initial_occ,noOther,active] at unit
  rw [show arrives P r (some m) m.dstFace = 1 by simp [arrives]] at unit
  by_cases zero : arity P r m.dstFace = 0
  · exact .inl zero
  right
  have pos : (1 : ℚ) ≤ arity P r m.dstFace := by
    exact_mod_cast Nat.pos_of_ne_zero zero
  cases tag : fMoves (k+1) with
  | none =>
    simp only [departs,tag,Option.elim,sub_zero] at unit
    linarith
  | some a =>
    by_cases h : a.srcFace = m.dstFace
    · exact ⟨a,rfl,h⟩
    · simp only [departs,tag,Option.elim,if_neg (Ne.symm h),sub_zero] at unit
      linarith

private theorem follow_trace (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) {f g : Fin n → ℚ}
    (fc : InwardUses P r i f) (gc : InwardUses P r j g)
    (fMoves gMoves : ∀ k, Option (BandMove P r k))
    (fv : ∀ k x, level P r x = k → f x = bandChange P r (fMoves k) x)
    (gv : ∀ k x, level P r x = k → g x = bandChange P r (gMoves k) x)
    {l : ℕ} (unit : ∀ q, 6*(l+1) ≤ height P r (corner q) →
      occupancyQ P (combine (initial P r) f g) q = 1)
    {k : ℕ} (high : l ≤ k) {m : BandMove P r k} (active : fMoves k = some m) :
    ∃ p : Face G, Strand P r m.srcFace (corner p) := by
  classical
  let M := Finset.univ.sup (fun p : Face G => height P r (corner p))
  have bounded (p : Face G) : height P r (corner p) ≤ M :=
    Finset.le_sup (f := fun p : Face G => height P r (corner p)) (Finset.mem_univ p)
  generalize eq : M - 6*k = l'
  induction l' using Nat.strong_induction_on generalizing k with
  | h delta ih =>
    have dst := m.dstHeight P r
    have occ := unit m.dstFace (by omega)
    rcases next_move P r c proper ij fc gc fMoves gMoves fv gv active occ with peak|⟨next,atNext,srcEq⟩
    · exact ⟨m.dstFace,.extend m.inward (.peak peak)⟩
    have later : M - 6*(k+1) < delta := by have := bounded m.dstFace; omega
    obtain ⟨p,path⟩ := ih _ later (k := k+1) (by omega) atNext rfl
    exact ⟨p,.extend m.inward (srcEq ▸ path)⟩

private theorem move_recognized {k : ℕ} (a m : BandMove P r k)
    (changed : bandChange P r (some a) m.black ≠ initial P r m.black) :
    a.srcFace = m.srcFace := by
  have mb : m.black ≠ a.white := fun e => by
    have h := m.inward.start.black
    simp [e,a.inward.white] at h
  have same : m.black = a.black := by
    by_contra h
    exact changed (by simp [bandChange,inwardPotential,h,mb])
  have white : m.white = a.white := by
    by_contra! h
    have before := a.inward.blackLegs m.white (same ▸ m.inward.across) h
    have ml := m.whiteLevel
    have al := a.blackLevel
    omega
  obtain ⟨on,off⟩ := (m.inward.tips P r m.srcFace).1.mpr rfl
  exact ((a.inward.tips P r m.srcFace).1.mp ⟨same ▸ on,white ▸ off⟩).symm

/-- Every active upper move in a common two-trace repair extends to an
integer peak along actual moves of its trace. A fractional peak elsewhere
does not affect this statement. -/
theorem PairBands.upper_move_reaches_integer_peak (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) {H : Fin n → ℚ} (bands : PairBands P r i j H)
    {l : ℕ} (unit : ∀ q, 6*(l+1) ≤ height P r (corner q) → occupancyQ P H q = 1)
    {a d : Face G} {b w : Fin n} {k : ℕ} (high : l ≤ k)
    (mv : Inward P r a d b w) (lb : level P r b = k) (moved : H b ≠ initial P r b) :
    ∃ p : Face G, Strand P r a (corner p) := by
  obtain ⟨f,g,rfl,fi,gi,fc,gc⟩ := bands.components
  obtain ⟨fm,fv⟩ := choose_band_moves P r fi
  obtain ⟨gm,gv⟩ := choose_band_moves P r gi
  let m : BandMove P r k := ⟨a,d,b,w,mv,lb,mv.flat.symm.trans lb⟩
  by_cases fb : f b = initial P r b
  · have gb : g b ≠ initial P r b := fun eq => moved (by simp [combine,fb,eq])
    have found := gv k b lb
    cases tag : gm k with
    | none => exact (gb (by simpa [tag,bandChange] using found)).elim
    | some loc =>
      have recognized := move_recognized P r loc m (by
        change bandChange P r (some loc) b ≠ initial P r b
        rw [←tag,←found]
        exact gb)
      change loc.srcFace = a at recognized
      have other : ∀ q, 6*(l+1) ≤ height P r (corner q) →
          occupancyQ P (combine (initial P r) g f) q = 1 := by
        simpa only [show combine (initial P r) g f = combine (initial P r) f g from
          funext (fun x => by simp [combine,add_comm])] using unit
      obtain ⟨p,path⟩ := follow_trace P r c proper ij.symm gc fc gm fm gv fv other high tag
      exact ⟨p,recognized ▸ path⟩
  · have found := fv k b lb
    cases tag : fm k with
    | none => exact (fb (by simpa [tag,bandChange] using found)).elim
    | some loc =>
      have recognized := move_recognized P r loc m (by
        change bandChange P r (some loc) b ≠ initial P r b
        rw [←tag,←found]
        exact fb)
      change loc.srcFace = a at recognized
      obtain ⟨p,path⟩ := follow_trace P r c proper ij fc gc fm gm fv gv unit high tag
      exact ⟨p,recognized ▸ path⟩

/-- The lowered white endpoint determines the black endpoint of the
same upper move, so white contact suffices to follow the integer trace. -/
theorem PairBands.upper_white_move_reaches_integer_peak (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) {H : Fin n → ℚ} (bands : PairBands P r i j H)
    {l : ℕ} (unit : ∀ q, 6*(l+1) ≤ height P r (corner q) → occupancyQ P H q = 1)
    {a d : Face G} {b w : Fin n} {k : ℕ} (high : l ≤ k)
    (mv : Inward P r a d b w) (lb : level P r b = k) (moved : H w ≠ initial P r w) :
    ∃ p : Face G, Strand P r a (corner p) := by
  obtain ⟨a',d',b',w',alt,hit,value,_⟩ := bands.moved_pair P r c proper ij moved
  have ww : w = w' := hit.resolve_left (fun e => by
    have col := mv.white
    simp [e,alt.start.black] at col)
  subst w'
  have dd : d = d' := by
    by_contra ne
    obtain ⟨wt,bt⟩ := (mv.tips P r d).2.mpr rfl
    have bt' := other_corners_shared (G.symmetric _ _ mv.across) wt bt alt.target (Ne.symm ne)
    have lo := wedge_corners P r mv.start bt'
    have hi := mv.rise
    have hi' := alt.rise
    have band := mv.band P r
    have band' := alt.band P r
    omega
  subst d'
  have bb : b = b' := next_white_unique mv.target
    (G.symmetric _ _ mv.across) (G.symmetric _ _ alt.across)
    ((mv.tips P r d).2.mpr rfl).2 ((alt.tips P r d).2.mpr rfl).2
  subst b'
  exact bands.upper_move_reaches_integer_peak P r c proper ij unit high mv lb (by rw [value]; linarith)

#print axioms PairBands.upper_move_reaches_integer_peak
#print axioms PairBands.upper_white_move_reaches_integer_peak
end HeZhang.FacialMap.Sphere.Branch222
