import HeZhangSphere.Split330IntegerHighComponent

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private def BoundaryFree (s : Face G → Bool) : Site G → Prop
  | corner _ => True
  | center x => ∀ e : Edge G, atVertex x e → ¬BondEdge s e

private theorem shore_of_clear_path {s : Face G → Bool} {g a : Face G}
    (p : Via (BoundaryFree s) (corner g) (corner a)) : s g = s a := by
  classical
  let Mark (z : Site G) : Prop := match z with
    | corner h => s h = s g
    | center v => Strict s (s g) v
  have propagate {v : Fin n} {h j : Face G} (vh : v ∈ h.val) (vj : v ∈ j.val)
      (clear : BoundaryFree s (center v)) (mark : s h = s g) : s j = s g := by
    by_cases same : j = h
    · exact same.symm ▸ mark
    obtain ⟨e,atV,es⟩ := incident_dual_edge vj vh same
    have edgeFlat : s (left G e) = s (right G e) :=
      Classical.not_not.mp (clear e atV)
    have js : j ∈ sides e := by rw [es]; simp
    have hs : h ∈ sides e := by rw [es]; simp
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at js hs
    have jFlat := js.elim (congrArg s) (fun eq => (congrArg s eq).trans edgeFlat.symm)
    have hFlat := hs.elim (congrArg s) (fun eq => (congrArg s eq).trans edgeFlat.symm)
    exact (jFlat.trans hFlat.symm).trans mark
  have fromRoot : Mark (corner g) := rfl
  have transMark {z : Site G} (walk : Relation.ReflTransGen
      (fun x y => Spoke x y ∧ BoundaryFree s x ∧ BoundaryFree s y) (corner g) z) : Mark z := by
    induction walk with
    | refl => exact fromRoot
    | tail _ step ih =>
      obtain ⟨arc,_,clear⟩ := step
      cases arc with
      | out uv => exact fun j jv => propagate uv jv clear ih
      | back uv => exact ih _ uv
      | across adj =>
        obtain ⟨h,j,_,xh,yh,_,_⟩ := edge_faces adj
        exact fun f yf => propagate yh yf clear (ih h xh)
  exact (transMark p.2).symm

private theorem clear_path {s : Face G → Bool} {D : Site G → Prop} {a b : Site G}
    (p : Via D a b) (safe : ∀ x, D x → BoundaryFree s x) :
    Via (BoundaryFree s) a b :=
  ⟨safe _ p.1,p.2.mono (fun _ _ e => ⟨e.1,safe _ e.2.1,safe _ e.2.2⟩)⟩

/-- The side of every face outside the cutoff layer's B component is
determined by its old height and its strict component. -/
theorem PureIntegerRoute.upper_missed_shores
    (d : PureIntegerRoute P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    (p : IntegerBackbone d.orientation (supp P d.f) r d.peaks.bPeak (d.top+1))
    (removed : p.removed = d.route.removed)
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail d.orientation e) = true →
      s (head d.orientation e) = true)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (upper : height P r (corner t) < 6*(i.val+1))
    (outT : s (tail d.orientation (p.removed i)) = true)
    (outH : s (head d.orientation (p.removed i)) = false) :
    s r = false ∧ s d.peaks.bPeak = true ∧
      (∀ g, height P r (corner g) < 6*(i.val+1) → s g = false) ∧
      (∀ g, Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.aPeak) →
        s g = false) ∧
      (∀ g, 6*(i.val+1) < height P r (corner g) →
        Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak) →
        s g = true) := by
  have boundary := d.upper_missed_bond part ac bc cc qa qb qc ra sq saddle none p
    removed closed ct cf upper outT outH
  let D (z : Site G) := height P r (corner t) < height P r z
  have rootFalse : s r = false := by
    cases h : s r
    · rfl
    · exact (Bool.false_ne_true (outH.symm.trans (p.follow s closed (p.from_root i) h))).elim
  have peakTrue : s d.peaks.bPeak = true := p.follow s closed (p.to_peak i) outT
  have below (g : Face G) (gh : height P r (corner g) < 6*(i.val+1)) : s g = false := by
    have hm := height_mod P r (corner g)
    simp [phase] at hm
    have root : height P r (corner r) < 6*i.val+2 := by rw [root_height]; omega
    have gLow : height P r (corner g) < 6*i.val+2 := by omega
    have path := spoke_low_connected P r gLow root
    have safe (z : Site G) (low : height P r z < 6*i.val+2) : BoundaryFree s z := by
      cases z with
      | corner _ => trivial
      | center v =>
        intro e ve hit
        have level := (boundary e hit v ve).1
        have vm := height_mod P r (center v)
        unfold Sphere.level at level
        cases c : P.part v <;> simp [phase,c] at vm <;> omega
    exact (shore_of_clear_path (clear_path path safe)).trans rootFalse
  have onA (g : Face G) (path : Via D (corner g) (corner d.peaks.aPeak)) : s g = false := by
    have safe (z : Site G) (toA : Via D z (corner d.peaks.aPeak)) : BoundaryFree s z := by
      cases z with
      | corner _ => trivial
      | center v =>
        intro e ve hit
        have toB := (boundary e hit v ve).2
        exact d.peaks.separate ⟨(via_symm toA).1,(via_symm toA).2.trans toB.2⟩
    have alongA {x y : Site G} (path : Via D x (corner d.peaks.aPeak))
        (fromY : Via D x y) : Via (BoundaryFree s) x y := by
      let E (z : Site G) := Via D z (corner d.peaks.aPeak)
      have walk : Relation.ReflTransGen (fun u v => Spoke u v ∧ E u ∧ E v) x y := by
        obtain ⟨_,walk⟩ := fromY
        induction walk with
        | refl => exact .refl
        | @tail b c _ last ih =>
          have current : Via D b (corner d.peaks.aPeak) := by
            have goBack := via_symm (show Via D x b from
              ⟨path.1,ih.mono (fun _ _ e => ⟨e.1,e.2.1.1,e.2.2.1⟩)⟩)
            exact ⟨goBack.1,goBack.2.trans path.2⟩
          have nextBack := via_symm (show Via D b c from ⟨last.2.1,.single last⟩)
          exact ih.tail ⟨last.1,current,⟨nextBack.1,nextBack.2.trans current.2⟩⟩
      exact clear_path (show Via E x y from ⟨path,walk⟩) safe
    obtain ⟨x,xw,xA⟩ := d.peaks.aRim
    have tFree : Via (BoundaryFree s) (corner t) (center x) :=
      ⟨trivial,.single ⟨Spoke.out xw.onFace,trivial,safe _ xA⟩⟩
    have tToPeak : Via (BoundaryFree s) (corner t) (corner d.peaks.aPeak) :=
      ⟨tFree.1,tFree.2.trans (alongA xA xA).2⟩
    exact (shore_of_clear_path (alongA path path)).trans
      ((shore_of_clear_path tToPeak).symm.trans (below t upper))
  refine ⟨rootFalse,peakTrue,below,onA,?_⟩
  intro g gh gB
  have hm := height_mod P r (corner g)
  simp [phase] at hm
  let K := 6*(i.val+1)+4
  have gHi : K < height P r (corner g) := by unfold K; omega
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  obtain ⟨a,ar,aPeak,_,path⟩ := via_up_to_positive_integer_peak P r noPeak gHi
  have toB : a = d.peaks.bPeak := by
    rcases ((d.peaks.vacancies a).mp aPeak).resolve_left ar with eq|eq
    · have weakPoint {z : Site G} (hh : K < height P r z) : D z := by
        change height P r (corner t) < _
        unfold K at hh
        omega
      have weak : Via D (corner g) (corner a) :=
        ⟨weakPoint path.1,path.2.mono (fun _ _ e => ⟨e.1,weakPoint e.2.1,weakPoint e.2.2⟩)⟩
      exact (d.peaks.separate (eq ▸ (show Via D (corner a) (corner d.peaks.bPeak) from
        ⟨(via_symm weak).1,(via_symm weak).2.trans gB.2⟩))).elim
    · exact eq
  have safe (z : Site G) (hi : K < height P r z) : BoundaryFree s z := by
    cases z with
    | corner _ => trivial
    | center v =>
      intro e ve hit
      have level := (boundary e hit v ve).1
      have vm := height_mod P r (center v)
      unfold Sphere.level at level
      unfold K at hi
      cases c : P.part v <;> simp [phase,c] at vm <;> omega
  exact (shore_of_clear_path (clear_path (toB ▸ path) safe)).trans peakTrue

/-- A strict upper missed cut is specified by the kept faces of one
B-component layer. Its old selected boundary has just the removed
port and a single return port at that layer. -/
theorem PureIntegerRoute.upper_missed_finite_ports
    (d : PureIntegerRoute P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    (p : IntegerBackbone d.orientation (supp P d.f) r d.peaks.bPeak (d.top+1))
    (removed : p.removed = d.route.removed)
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail d.orientation e) = true →
      s (head d.orientation e) = true)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (upper : height P r (corner t) < 6*(i.val+1))
    (outT : s (tail d.orientation (p.removed i)) = true)
    (outH : s (head d.orientation (p.removed i)) = false) :
    ∃ (back : Edge G) (kept : Finset (Face G)), back ≠ p.removed i ∧
      s (tail d.orientation back) = false ∧ s (head d.orientation back) = true ∧
      (∀ e : Edge G, BondEdge s e ∧ selected P r e ↔ e = p.removed i ∨ e = back) ∧
      tail d.orientation (p.removed i) ∈ kept ∧ head d.orientation (p.removed i) ∉ kept ∧
      (∀ g ∈ kept, height P r (corner g) = 6*(i.val+1) ∧
        Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak)) ∧
      ∀ g : Face G, s g = true ↔ g ∈ kept ∨
        6*(i.val+1) < height P r (corner g) ∧
          Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak) := by
  classical
  have ⟨_,_,below,aShore,bShore⟩ := d.upper_missed_shores part ac bc cc qa qb qc ra sq saddle none
    p removed closed ct cf upper outT outH
  obtain ⟨back,ne,bt,bh,ports,layer⟩ := d.upper_missed_port_pair part ac bc cc qa qb qc ra sq saddle none
    p removed closed ct cf upper outT outH
  let D (z : Site G) := height P r (corner t) < height P r z
  let kept := Finset.univ.filter (fun g : Face G => height P r (corner g) = 6*(i.val+1) ∧ s g = true)
  have tailKept : tail d.orientation (p.removed i) ∈ kept :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(layer _ (.inl rfl)).2 _
      (main_tail_side _ _) |>.1,outT⟩
  have headOmitted : head d.orientation (p.removed i) ∉ kept := by
    intro hm
    exact Bool.false_ne_true (outH.symm.trans (Finset.mem_filter.mp hm).2.2)
  have keptData {g : Face G} (mem : g ∈ kept) :
      height P r (corner g) = 6*(i.val+1) ∧ Via D (corner g) (corner d.peaks.bPeak) := by
    have ⟨lev,mark⟩ := (Finset.mem_filter.mp mem).2
    refine ⟨lev,(d.peaks.cover _ (lev ▸ upper)).resolve_left ?_⟩
    intro a
    exact Bool.false_ne_true ((aShore g a).symm.trans mark)
  refine ⟨back,kept,ne,bt,bh,ports,tailKept,headOmitted,fun _ => keptData,fun g => ?_⟩
  constructor
  · intro mark
    by_cases gh : height P r (corner g) = 6*(i.val+1)
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gh,mark⟩)
    have hi : 6*(i.val+1) < height P r (corner g) := by
      by_contra! low
      have lt := lt_of_le_of_ne low gh
      exact Bool.false_ne_true ((below g lt).symm.trans mark)
    exact .inr ⟨hi,(d.peaks.cover _ (upper.trans hi)).resolve_left (fun a =>
      Bool.false_ne_true ((aShore g a).symm.trans mark))⟩
  · rintro (mem|⟨hi,b⟩)
    · exact (Finset.mem_filter.mp mem).2.2
    · exact bShore g hi b

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.upper_missed_shores

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.upper_missed_finite_ports
