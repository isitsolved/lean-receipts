import HeZhangSphere.Takeover330IntegerSaddleShore
import HeZhangSphere.ParallelLevelCountsMass
import HeZhangSphere.Parallel330IntegerBelt

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private section_straddles from HeZhangSphere.Split330IntegerHighPorts
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent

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

/-- A released port leaving the actual saddle touches one of the two
old full ears. That ear is unavailable to the strict-shore matching. -/
theorem PureIntegerCapped.saddle_port_exposes_ear {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d) (sq : r.val.length = 4)
    {x y : Fin n} (xy : x ≠ y) (wx : LowWedge P r t x) (wy : LowWedge P r t y)
    {s : Face G → Bool} {i : Fin (d.top+1)}
    (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    ∃ v, FullEar P r (i.val+1) v ∧ ¬Strict s true v := by
  let e := p.path.removed i
  have hit : 0 < load P (integerSection d.f (i.val+1)) e := by
    change 0 < load P (integerSection d.f (i.val+1)) (p.path.removed i)
    rw [p.sameRemoved]
    exact (d.route.port i).2.2
  have whiteEnd : ∃ v, atVertex v e ∧ P.part v = true ∧ d.f v = (i.val : ℚ) := by
    have straddle := section_straddles d.binary (repaired_natural d (by omega)) (by omega) hit
    have bw : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
    have bin := d.binary e
    have next : ((i.val+1 : ℕ) : ℚ) = (i.val : ℚ)+1 := by norm_num
    have prec : i.val+1-1 = i.val := by omega
    rw [prec,next] at straddle
    cases co : P.part (src G e)
    · have wc : P.part (dst G e) = true := by simpa [co] using bw
      have hi := straddle.resolve_left (fun ⟨a,b⟩ => by simp [load,co,a,b] at bin; linarith)
      exact ⟨dst G e,.inr rfl,wc,hi.2⟩
    · have hi := straddle.resolve_right (fun ⟨a,b⟩ => by simp [load,co,a,b] at bin; linarith)
      exact ⟨src G e,.inl rfl,co,hi.1⟩
  obtain ⟨v,ve,white,vf⟩ := whiteEnd
  have inc (g : Face G) (side : g ∈ sides e) : v ∈ g.val :=
    ve.elim (fun eq => eq ▸ (side_contains side).1) (fun eq => eq ▸ (side_contains side).2)
  have vt := inc t (tailSaddle ▸ main_tail_side d.orientation e)
  have oldUpper := integral_corner_rim_level_le P r atSaddle.symm vt
  obtain ⟨a,b,w,mv,first⟩ := d.first
  have noW : w ∉ t.val := ((mv.tips P r t).1.mpr rfl).2
  have notB : v ≠ b := fun eq => by rw [eq,mv.start.black] at white; contradiction
  have kept : d.f v = initial P r v := by
    by_cases low : level P r v < i.val+1
    · exact d.fixed v (by omega)
    · have rank : level P r v = height P r (corner t)/6 := by omega
      rw [first v rank]
      have notW : v ≠ w := fun eq => noW (eq ▸ vt)
      simp [notB,notW]
  have lev : level P r v = i.val := by
    rw [kept,initial] at vf
    exact_mod_cast vf
  have vLow : height P r (center v) < height P r (corner t) := by
    have mod := height_mod P r (center v)
    simp [phase,white] at mod
    unfold level at lev
    omega
  have ear : FullEar P r (i.val+1) v := by
    rcases double_integer_low_white P r sq xy wx wy vt white vLow with eq|eq
    · exact eq.symm ▸ full_ear_of_low_wedge atSaddle.symm wx
    · exact eq.symm ▸ full_ear_of_low_wedge atSaddle.symm wy
  have sideH : head d.orientation e ∈ sides e := by rw [main_sides d.orientation]; simp
  exact ⟨v,ear,fun pure => Bool.false_ne_true (outH.symm.trans (pure _ (inc _ sideH)))⟩

/-- A saddle section at the end of the route retains the terminal
triangle and leaves at most one old full ear available to its strict
shore. -/
theorem PureIntegerCapped.saddle_terminal_keeps_cap_and_bounds_ears
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (atSaddle : 6*(d.top+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed (Fin.last d.top))) = true)
    (outH : s (head d.orientation (p.path.removed (Fin.last d.top))) = false) :
    d.exit = t ∧ t ≠ p.endC ∧ s t = true ∧ s p.endC = true ∧
      (Finset.univ.filter (fun v : Fin n => FullEar P r (d.top+1) v ∧ Strict s true v)).card ≤ 1 := by
  have exit : d.exit = t := d.exit_component.resolve_right (fun path => by
    have higher := path.1
    change height P r (corner t) < height P r (corner d.exit) at higher
    rw [d.exit_height,atSaddle] at higher
    exact (Nat.lt_irrefl _ higher))
  have tailSaddle : tail d.orientation (p.path.removed (Fin.last d.top)) = t := by
    rw [p.sameRemoved,d.route.arrive,exit]
  obtain ⟨x,y,xy,wx,wy,_⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨v,ear,notPure⟩ := p.saddle_port_exposes_ear sq xy wx wy
    (by simpa using atSaddle) tailSaddle outH
  obtain ⟨ne,kept,cKept,_,_⟩ :=
    p.last_cut_keeps_cap part ac bc cc qa qb qc ra sq none closed outT
  refine ⟨exit,?_,?_,cKept,?_⟩
  · simpa only [exit] using ne
  · simpa only [exit] using kept
  · have ear' : FullEar P r (d.top+1) v := by simpa using ear
    have mem : v ∈ fullEars P r (d.top+1) := (mem_fullEars P r).mpr ear'
    have sub : Finset.univ.filter (fun v : Fin n => FullEar P r (d.top+1) v ∧ Strict s true v)
        ⊆ (fullEars P r (d.top+1)).erase v := by
      intro w hw
      obtain ⟨_,ear,pure⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun eq => notPure (eq ▸ pure),(mem_fullEars P r).mpr ear⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem mem] at bound
    have two := fullEars_card_le_two P r sq (h := d.top+1) (by omega)
    omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_port_exposes_ear
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_terminal_keeps_cap_and_bounds_ears
