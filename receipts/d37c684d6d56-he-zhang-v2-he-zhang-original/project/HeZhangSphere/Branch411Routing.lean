import HeZhangSphere.Branch411UpMatch
import HeZhangSphere.Branch222Exits

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch330 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem separate_termini {region : Site G → Prop} {a b u v}
    (first : Via region a u) (second : Via region b v) (apart : ¬Via region a b) :
    ¬Via region u v := by
  intro path
  exact apart ⟨first.1,first.2.trans (path.2.trans (via_symm second).2)⟩

private theorem connect_above {z a b u v : Site G} {k : ℕ} (higher : k < height P r z)
    (za : Spoke z a) (zb : Spoke z b)
    (first : Via (fun t => height P r z < height P r t) a u)
    (second : Via (fun t => height P r z < height P r t) b v) :
    Via (fun t => k < height P r t) u v := by
  have lift {a u : Site G} (step : Spoke z a) (path : Via (fun t => height P r z < height P r t) a u) :
      Via (fun t => k < height P r t) z u :=
    ⟨higher,(Relation.ReflTransGen.single ⟨step,higher,higher.trans path.1⟩).trans
      (path.2.mono (fun _ _ e => ⟨e.1,higher.trans e.2.1,higher.trans e.2.2⟩))⟩
  have back := via_symm (lift za first)
  exact ⟨back.1,back.2.trans (lift zb second).2⟩

/-- When all non-source colors have positive integer occupancy, each
of the two strict branches of a fractional saddle leads to a centroid
peak. Both first spokes and the separation of those peaks are retained. -/
theorem fractional_peak_routes (c : Face G → ZMod 3)
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    (occupied : ∀ q : Face G, c q ≠ c r → arity P r q ≠ 0)
    {v : Fin n} (crit : Critical P r (center v)) :
    ∃ (a b : Site G) (u w : Fin n), CenterPeak P r u ∧ CenterPeak P r w ∧
      Branch222.ExitTo P r v a (center u) ∧ Branch222.ExitTo P r v b (center w) ∧
      ¬Via (fun t => height P r (center v) < height P r t) (center u) (center w) := by
  have finish {g t} (path : Strand P r g t) (color : c g ≠ c r) :
      ∃ u, t = center u ∧ CenterPeak P r u := by
    have endpoint := path.endpoint P r c proper
    cases t with
    | center u => exact ⟨u,rfl,endpoint⟩
    | corner q => exact False.elim (occupied q (fun e => color (endpoint.1.symm.trans e)) endpoint.2)
  rcases crit with ⟨q,h⟩|⟨q,b,t,h⟩
  · obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨j,ej⟩ := L.corners q h.incident
    obtain ⟨_,z,_,_,wedge,_⟩ := third_terminal P r h
    obtain ⟨prior,u,fan,ar⟩ := low_wedge_predecessor P r wedge
    have qr := arrival_color P r c proper fan ar
    have go {w} (touch : Touch q.val v w) : ∃ p, CenterPeak P r p ∧ Branch222.ExitTo P r v (center w) (center p) := by
      have adj := touch_adj (List.mem_toFinset.mp q.property) touch
      have high := third_side_high P r h touch
      have above : height P r (center v) < height P r (center w) := by omega
      rcases third_entrance P r h touch with immediate|⟨g,wg,ng,rise,p,path⟩
      · exact ⟨w,immediate,⟨.across adj,above,.refl⟩⟩
      obtain ⟨i,ei⟩ := L.neighbors w adj
      have ji : j ≠ i := (L.touches j i).mp (by simpa [ej,ei] using touch)
      have gc : c g ≠ c r := by
        intro eq
        have cg := opposite_phase c proper L ei wg ng
        exact ji (L.faces (around_distinct G c proper (L.incident j) (L.incident i)
          ((congrArg c ej).trans (qr.trans (eq.symm.trans cg)))))
      obtain ⟨p,rfl,hp⟩ := finish path gc
      have gh : height P r (center v) < height P r (corner g) := by omega
      exact ⟨p,hp,⟨.across adj,above,(Relation.ReflTransGen.single ⟨Spoke.back wg,above,gh⟩).trans
        (strand_above P r path gh).2⟩⟩
    obtain ⟨u,pu,first⟩ := go tx
    obtain ⟨w,pw,second⟩ := go ty
    exact ⟨_,_,u,w,pu,pw,first,second,separate_termini first.2 second.2 (third_split P r h tx ty xy)⟩
  · obtain ⟨i,j,ij,bi,vi,bj,vj,⟨ti,pi⟩,⟨tj,pj⟩⟩ := two_thirds_strands P r h
    obtain ⟨_,k,_,_,ht⟩ := two_thirds_trace P r h
    have qr := fan_root_color P r c proper h.fan
    have go {g : Face G} {t : Site G} (bg : b ∈ g.val) (vg : v ∈ g.val) (path : Strand P r g t) :
        ∃ u, t = center u ∧ CenterPeak P r u ∧ Branch222.ExitTo P r v (corner g) (center u) := by
      have gq : g ≠ q := fun eq => h.outside (eq ▸ vg)
      have color : c g ≠ c r := fun eq => gq (around_distinct G c proper bg h.fan.2.1 (eq.trans qr.symm))
      obtain ⟨u,rfl,peak⟩ := finish path color
      have high := h.fan.2.2 g bg gq
      exact ⟨u,rfl,peak,.back vg,strand_above P r path (by omega)⟩
    obtain ⟨u,_,pu,first⟩ := go bi vi pi
    obtain ⟨w,_,pw,second⟩ := go bj vj pj
    have apart := two_thirds_split P r h
    have sep : ¬Via (fun t => height P r (center v) < height P r t) (corner i) (corner j) := by
      dsimp only at apart
      rcases two_thirds_sides P r h ij bi vi bj vj with ⟨hi,hj⟩|⟨hj,hi⟩ <;> rw [hi,hj] at apart
      · exact apart
      · exact fun path => apart (via_symm path)
    exact ⟨_,_,u,w,pu,pw,first,second,separate_termini first.2 second.2 sep⟩

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- An integer saddle either has an upward strand to an integer peak or
has two distinct incoming wedges. Two competing pairs of fractional
termini would connect the lower saddle's separated high branches. -/
theorem integer_exit_or_double (ra : r.val ∈ A) (sq : r.val.length = 4) {q : Face G}
    (qs : 2 ≤ arity P r q) :
    (∃ b p w, Lands P r q b (.integer p w)) ∨
    (∃ x y, x ≠ y ∧ LowWedge P r q x ∧ LowWedge P r q y) := by
  classical
  rcases saddle_wedges P r qs with ⟨a,b,ab,ha,hb⟩|double
  · apply Or.inl
    obtain ⟨e,ea⟩ := Track.lands P r (Track.start qs ha)
    obtain ⟨i,ib⟩ := Track.lands P r (Track.start qs hb)
    cases e with
    | integer p w => exact ⟨a,p,w,ea⟩
    | fractional u =>
      cases i with
      | integer p w => exact ⟨b,p,w,ib⟩
      | fractional w =>
        exfalso
        have uw : u ≠ w := by rintro rfl; exact ab (ea.unique_origin P r ib).2
        have peakMem {v} (h : CenterPeak P r v) : v ∈ fractionalPeaks P r := Finset.mem_filter.mpr ⟨by simp,h⟩
        have sub : ({u,w} : Finset _) ⊆ fractionalPeaks P r := by
          intro v hv
          simp only [Finset.mem_insert,Finset.mem_singleton] at hv
          rcases hv with rfl|rfl
          · exact peakMem (ea.peak P r)
          · exact peakMem (ib.peak P r)
        have pair := Finset.card_le_card sub
        rw [Finset.card_pair uw] at pair
        obtain ⟨v,crit⟩ := two_fractional_peaks_have_critical P r part ac bc cc qa qb qc ra sq pair
        have pos : 0 < (saddles P r).card := Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨by simp,qs⟩⟩
        have cap := joint_peak_quota P r part ac bc cc qa qb qc ra sq
        have both : ({u,w} : Finset _) = fractionalPeaks P r :=
          Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair uw]; omega)
        let c : Face G → ZMod 3 := classColor A B
        have proper := classColor_proper part ac bc cc
        have prof := exact_point_profile P r part ac bc cc qa qb qc ra sq
        have occupied (g : Face G) (color : c g ≠ c r) (hole : arity P r g = 0) : False := by
          have noA : g.val ∉ A := fun m => color (by simp [c,classColor,ra,m])
          have no {X : List (List (Fin n))} (h : slots P r 0 X = 0) (m : g.val ∈ X) : False := by
            have count := List.countP_eq_zero.mp h _ m
            simpa [faceArity,List.mem_toFinset.mp g.property,hole] using count
          rcases List.mem_append.mp (part.mem_iff.mpr (List.mem_toFinset.mp g.property)) with ab|cg
          · exact no prof.1 ((List.mem_append.mp ab).resolve_left noA)
          · exact no prof.2.1 cg
        obtain ⟨p,t,x,y,px,py,ex,ey,splitFrac⟩ := fractional_peak_routes P r c proper occupied crit
        have same {v} (z : CenterPeak P r v) : v = u ∨ v = w := by
          have h' := peakMem z
          rwa [←both,Finset.mem_insert,Finset.mem_singleton] at h'
        have xy : x ≠ y := by rintro rfl; exact splitFrac ⟨(via_symm ex.2).1,.refl⟩
        have orient {D : Site G → Prop} (no : ¬Via D (center x) (center y)) : ¬Via D (center u) (center w) := by
          rcases same px with e|e <;> rcases same py with f|f <;> rw [e,f] at no
          · exact False.elim (xy (e.trans f.symm))
          · exact no
          · exact fun h => no (via_symm h)
          · exact False.elim (xy (e.trans f.symm))
        have left := Branch222.landing_above P r ea
        have right := Branch222.landing_above P r ib
        have splitInt := separate_termini left right (Branch222.integer_split P r ha hb ab)
        have qmod := height_mod P r (corner q)
        have vmod := height_mod P r (center v)
        have neq : height P r (corner q) ≠ height P r (center v) := by
          cases col : P.part v <;> simp [phase,col] at qmod vmod <;> omega
        rcases lt_or_gt_of_ne neq with lo|hi
        · have no := orient (D := fun z => height P r (corner q) < height P r z)
          have fromFrac := connect_above P r lo ex.1 ey.1 ex.2 ey.2
          have either : Via (fun z => height P r (corner q) < height P r z) (center u) (center w) := by
            rcases same px with e|e <;> rcases same py with f|f <;> rw [e,f] at fromFrac
            · exact False.elim (xy (e.trans f.symm))
            · exact fromFrac
            · exact via_symm fromFrac
            · exact False.elim (xy (e.trans f.symm))
          exact splitInt either
        · exact orient splitFrac (connect_above P r hi (.out ha.onFace) (.out hb.onFace) left right)
  · exact Or.inr double

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.fractional_peak_routes
#print axioms HeZhang.FacialMap.Sphere.Branch411.integer_exit_or_double
