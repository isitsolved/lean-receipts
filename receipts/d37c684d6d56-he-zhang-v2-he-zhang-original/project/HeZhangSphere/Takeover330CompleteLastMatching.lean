import HeZhangSphere.Takeover330CompleteLastCharge
import HeZhangSphere.Takeover330CompleteSaddleA

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600 Seam
open scoped Classical BigOperators
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal
open private height_level_high_iff from HeZhangSphere.Branch330IntegerLowCharge
open private Disk.matched_mass from HeZhangSphere.ParallelSharedNineMatching

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Each full old ear at the double-saddle level touches the black tip
of the narrow wedge on the saddle face. -/
theorem full_ear_touches_saddle_wedge
    (sq : r.val.length = 4) {h : ℕ} (positive : 0 < h)
    (levelT : height P r (corner t) = 6*h)
    {x y b u : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    (bW : HighWedge P r t b) (ear : FullEar P r h u) : Touch t.val b u := by
  classical
  have xe := full_ear_of_low_wedge levelT xW
  have ye := full_ear_of_low_wedge levelT yW
  have two := fullEars_card_le_two P r sq positive
  have identity : u = x ∨ u = y := by
    by_contra! ne
    have sub : ({u,x,y} : Finset (Fin n)) ⊆ fullEars P r h := by
      intro z elem
      simp only [Finset.mem_insert,Finset.mem_singleton] at elem
      rcases elem with rfl|rfl|rfl
      · exact (mem_fullEars P r).mpr ear
      · exact (mem_fullEars P r).mpr xe
      · exact (mem_fullEars P r).mpr ye
    have bound := Finset.card_le_card sub
    simp [ne.1,ne.2,xy] at bound
    omega
  let tm := List.mem_toFinset.mp t.property
  have onRim {z : Fin n} (bz : Touch t.val b z) : z = x ∨ z = y := by
    have white : P.part z = true := by simp [P.cross _ _ (touch_adj tm bz),bW.black]
    exact double_integer_low_white P r sq xy xW yW (touch_ends bz).2 white (bW.low _ bz)
  obtain ⟨z,w,zw,bz,bw⟩ := two_neighbors tm bW.onFace
  rcases onRim bz with zx|zy <;> rcases onRim bw with wx|wy
  · exact (zw (zx.trans wx.symm)).elim
  · exact identity.elim (fun e => (e.trans zx.symm) ▸ bz) (fun e => (e.trans wy.symm) ▸ bw)
  · exact identity.elim (fun e => (e.trans wx.symm) ▸ bw) (fun e => (e.trans zy.symm) ▸ bz)
  · exact (zw (zy.trans wy.symm)).elim

/-- With the A cap omitted at the last lower layer, the original
strict high B vertices are all retained and neither full ear survives. -/
theorem PureIntegerCapped.last_lower_B_strict_and_ears_out
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    let D := fun z => height P r (corner t) < height P r z
    (∀ v, Via D (center v) (corner d.peaks.bPeak) → Strict s true v) ∧
    (∀ v, Via D (center v) (corner d.peaks.aPeak) → ¬Strict s true v) ∧
    (∀ v, FullEar P r (i.val+2) v → ¬Strict s true v) := by
  classical
  let H := height P r (corner t)
  let D (z : Site G) := H < height P r z
  obtain ⟨_,_,tTrue,_,aShore,bShore⟩ := p.last_lower_missed_shores part ac bc cc qa qb qc ra sq
    saddle none closed ct cf last outT outH
  have high (v : Fin n) (vh : D (center v)) {q : Face G} (vq : v ∈ q.val) :
      H ≤ height P r (corner q) := by
    have rad := height_of_radius P r vq
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    unfold D H at *
    cases color : P.part v <;> simp [phase,color] at rad <;> omega
  have attach {v : Fin n} {q u : Face G} (vPath : Via D (center v) (corner u))
      (vq : v ∈ q.val) (qHigh : D (corner q)) : Via D (corner q) (corner u) :=
    ⟨qHigh,(Relation.ReflTransGen.single ⟨Spoke.out vq,qHigh,vPath.1⟩).trans vPath.2⟩
  have aOmit {v : Fin n} (vA : Via D (center v) (corner d.peaks.aPeak))
      (q : Face G) (vq : v ∈ q.val) (qt : q ≠ t) : s q = false := by
    rcases eq_or_lt_of_le (high v vA.1 vq) with eq|strict
    · exact ((p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf
        last outT outH eq.symm qt vq).1 vA).trans aFalse
    · exact (aShore q (attach vA vq strict)).trans aFalse
  refine ⟨?_,?_,?_⟩
  · intro v vB q vq
    by_cases qt : q = t
    · exact qt.symm ▸ tTrue
    rcases eq_or_lt_of_le (high v vB.1 vq) with eq|strict
    · exact (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf
        last outT outH eq.symm qt vq).2 vB
    · exact bShore q (attach vB vq strict)
  · intro v vA pure
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨q,qt,vq⟩ : ∃ q : Face G, q ≠ t ∧ v ∈ q.val := by
      by_cases eq : L.face 0 = t
      · exact ⟨L.face 1,fun same => (show (0 : Fin 3) ≠ 1 by decide)
          (L.faces (eq.trans same.symm)),L.incident 1⟩
      · exact ⟨L.face 0,eq,L.incident 0⟩
    exact Bool.false_ne_true ((aOmit vA q vq qt).symm.trans (pure q vq))
  · intro v ear pure
    obtain ⟨x,y,xy,xW,yW,_⟩ :=
      no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    obtain ⟨b,bW,bA⟩ := d.peaks.aRim
    have bv := full_ear_touches_saddle_wedge sq (by omega) last.symm xy xW yW bW ear
    obtain ⟨q,z,qz,bq,vq,bz,vz⟩ := edge_faces (touch_adj (List.mem_toFinset.mp t.property) bv)
    by_cases qt : q = t
    · have zt : z ≠ t := fun e => qz (qt.trans e.symm)
      exact Bool.false_ne_true ((aOmit bA z bz zt).symm.trans (pure z vz))
    · exact Bool.false_ne_true ((aOmit bA q bq qt).symm.trans (pure q vq))

/-- Every actual matching edge leaving the full retained B component
has a white mate in the cutoff layer, outside the component. At least
two distinct such mates are required. -/
theorem PureIntegerCapped.last_lower_B_requires_two_cutoff_mates
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    2 ≤ (Finset.univ.filter (fun v : Fin n => Strict s true v ∧ P.part v = true ∧
      level P r v = i.val+1 ∧
      Via (fun z => height P r (corner t) < height P r z)
        (center (M.mate v)) (corner d.peaks.bPeak) ∧
      ∃! q : Face G, v ∈ q.val ∧ height P r (corner q) = 6*(i.val+1))).card := by
  classical
  let h := i.val+2
  let D (z : Site G) := height P r (corner t) < height P r z
  let S (q : Face G) := decide (6*(i.val+1) < height P r (corner q) ∧ s q = true)
  let R (v : Fin n) := decide (Via D (center v) (corner d.peaks.bPeak))
  have hi (v : Fin n) : D (center v) ↔ h ≤ level P r v := by
    unfold D
    rw [←last]
    exact height_level_high_iff P r h v
  obtain ⟨bAll,aOut,earOut⟩ := p.last_lower_B_strict_and_ears_out part ac bc cc qa qb qc ra sq
    saddle none closed ct cf last aFalse outT outH
  have old {v : Fin n} {q : Face G} (high : D (center v)) (vq : v ∈ q.val) :
      6*h ≤ height P r (corner q) := by
    have rad := height_of_radius P r vq
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    unfold D at high
    change 6*(i.val+2) ≤ _
    cases color : P.part v <;> simp [phase,color] at rad <;> omega
  have intoS {v : Fin n} (vB : Via D (center v) (corner d.peaks.bPeak)) : Strict S true v := by
    intro q vq
    have lev := old vB.1 vq
    exact decide_eq_true ⟨by unfold h at lev; omega,bAll v vB q vq⟩
  have offS {v : Fin n} (pure : Strict S true v) : Strict s true v :=
    fun q vq => (of_decide_eq_true (pure q vq)).2
  have eqB : saddleStrictComponent P r S h d.peaks.bPeak = R := by
    funext v
    have convert : Via (fun z => 6*h < height P r z) (center v) (corner d.peaks.bPeak) ↔
        Via D (center v) (corner d.peaks.bPeak) := by simp [D,h,last]
    unfold saddleStrictComponent R
    have iff : (Strict S true v ∧ Via (fun z => 6*h < height P r z) (center v) (corner d.peaks.bPeak)) ↔
        Via D (center v) (corner d.peaks.bPeak) :=
      ⟨fun x => convert.mp x.2,fun x => ⟨intoS x,convert.mpr x⟩⟩
    by_cases yes : Via D (center v) (corner d.peaks.bPeak)
    · simp [yes,iff.mpr yes]
    · exact (decide_eq_false (fun x => yes (iff.mp x))).trans (decide_eq_false yes).symm
  have eqA : saddleStrictComponent P r S h d.peaks.aPeak = fun _ => false := by
    funext v
    unfold saddleStrictComponent
    apply decide_eq_false
    intro ⟨pure,pth⟩
    exact aOut v (by simpa [h,last] using pth) (offS pure)
  have below (q : Face G) (low : height P r (corner q) < 6*h) : S q = false := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    have le : height P r (corner q) ≤ 6*(i.val+1) := by unfold h at low; omega
    simp [S,Nat.not_lt_of_ge le]
  have noEars : Finset.univ.filter (fun v : Fin n => FullEar P r h v ∧ Strict S true v) = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro v mem
    obtain ⟨_,ear,pure⟩ := Finset.mem_filter.mp mem
    exact earOut v ear (offS pure)
  have split := d.peaks.saddle_charge_split last below
  dsimp only at split
  change charge P S true = ((Finset.univ.filter (fun v : Fin n =>
      FullEar P r h v ∧ Strict S true v)).card : ℤ) -
    (∑ v : Fin n, if saddleStrictComponent P r S h d.peaks.aPeak v then spin P v else 0) -
    (∑ v : Fin n, if saddleStrictComponent P r S h d.peaks.bPeak v then spin P v else 0) at split
  rw [noEars,eqA,eqB] at split
  simp at split
  have base := p.last_lower_B_cap_charge part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last outT outH aFalse
  change charge P S true ≤ -2 at base
  have mass : 2 ≤ (∑ v : Fin n, if R v then spin P v else 0) := by omega
  have gate {v w : Fin n} (on : R v = true) (off : R w = false) (adj : w ∈ G.neighbors v) :
      P.part v = false ∧ P.part w = true ∧ level P r w+1 = h := by
    have vB : Via D (center v) (corner d.peaks.bPeak) := of_decide_eq_true on
    have wl : level P r w < h := by
      apply Nat.lt_of_not_ge
      intro hh
      have wh := (hi w).mpr hh
      have path : Via D (center w) (corner d.peaks.bPeak) :=
        ⟨wh,(Relation.ReflTransGen.single ⟨Spoke.across (G.symmetric _ _ adj),wh,vB.1⟩).trans vB.2⟩
      exact Bool.false_ne_true (off.symm.trans (decide_eq_true path))
    have vl := (hi v).mp vB.1
    cases color : P.part v
    · have white : P.part w = true := by simp [P.cross _ _ adj,color]
      have step := level_step r adj color
      exact ⟨rfl,white,by rcases step with eq|eq <;> omega⟩
    · have black : P.part w = false := by simp [P.cross _ _ adj,color]
      have step := level_step r (G.symmetric _ _ adj) black
      rcases step with eq|eq <;> omega
  have portsEq := Disk.matched_mass P R M
  have count : 2 ≤ (matchingPorts R M).card := by
    have sum : (∑ v ∈ matchingPorts R M, spin P v) = ((matchingPorts R M).card : ℤ) := by
      trans ∑ _v ∈ matchingPorts R M, (1 : ℤ)
      · apply Finset.sum_congr rfl
        intro v mem
        obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp mem).2
        simp [spin,(gate on (by simpa using off) (M.adjacent v)).1]
      · simp
    rw [portsEq,←Finset.sum_filter] at mass
    change 2 ≤ (∑ v ∈ matchingPorts R M, spin P v) at mass
    rw [sum] at mass
    omega
  let mate : Fin n ↪ Fin n := ⟨M.mate,fun x y eq => by simpa only [M.invol] using congrArg M.mate eq⟩
  apply count.trans
  rw [←Finset.card_map mate]
  apply Finset.card_le_card
  intro v mem
  obtain ⟨w,wm,rfl⟩ := Finset.mem_map.mp mem
  obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp wm).2
  obtain ⟨_,white,lev⟩ := gate on (by simpa using off) (M.adjacent w)
  have wB : Via D (center w) (corner d.peaks.bPeak) := of_decide_eq_true on
  have pure := paired w (bAll w wB)
  have vLevel : level P r (M.mate w) = i.val+1 := by unfold h at lev; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,pure,white,vLevel,
    by simpa [mate,M.invol] using wB,?_⟩
  change ∃! q : Face G, M.mate w ∈ q.val ∧ _
  have vHeight : height P r (center (M.mate w))+2 = 6*h := by
    have mod := height_mod P r (center (M.mate w))
    simp [phase,white] at mod
    unfold level at lev
    omega
  have qHeight {q : Face G} (vq : M.mate w ∈ q.val) :
      height P r (corner q) = 6*h ∨ height P r (corner q) = 6*(i.val+1) := by
    have rad := height_of_radius P r vq
    simp [phase,white] at rad
    unfold h at vHeight ⊢
    omega
  have out : ∃ q : Face G, M.mate w ∈ q.val ∧ height P r (corner q) = 6*(i.val+1) := by
    apply Classical.byContradiction
    intro no
    exact earOut (M.mate w)
      ⟨white,vHeight,fun q vq => (qHeight vq).resolve_right (fun qh => no ⟨q,vq,qh⟩)⟩ pure
  obtain ⟨q,vq,qh⟩ := out
  obtain ⟨a,b,ab,wa,va,wb,vb⟩ := edge_faces (M.adjacent w)
  have aH := old wB.1 wa
  have bH := old wB.1 wb
  refine ⟨q,⟨vq,qh⟩,?_⟩
  rintro z ⟨vz,zh⟩
  have qa : q ≠ a := by intro eq; rw [eq] at qh; unfold h at aH; omega
  have qb : q ≠ b := by intro eq; rw [eq] at qh; unfold h at bH; omega
  rcases triangle_faces vq va vb qa qb ab vz with eq|eq|eq
  · exact eq
  · rw [eq] at zh; unfold h at aH; omega
  · rw [eq] at zh; unfold h at bH; omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.full_ear_touches_saddle_wedge
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_B_strict_and_ears_out
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_B_requires_two_cutoff_mates
