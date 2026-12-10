import HeZhangSphere.Branch222CommonUpperClosed
import HeZhangSphere.Branch222WhiteBridge
import HeZhangSphere.Branch222RaisedFar

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial occupancyQ)
open private common_unit_inward from HeZhangSphere.Branch222CommonUpperClosed
open private transVia from HeZhangSphere.Sprint222CommonHighSeparated
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- If the two-thirds anchor is on the root shore, the cut transfers to
the paired inward potential. Even at the saddle height it can be
excluded by separation after admitting the other saddle as a bridge. -/
theorem no_raised_junction_bond_on_root
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j p t o : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (up : ∀ q, arity P r q = 0 → c q = c i → q = p)
    (ut : ∀ q, arity P r q = 0 → c q = c j → q = t)
    (data : TracedCommonBands P r u i j F) (stop : EndedRay P r (height P r (corner u)/6))
    {b v : Fin n} (two : TwoThirds P r u b v o) {D : Site G → Prop}
    (higher : ∀ z, height P r (center v) < height P r z → D z)
    (peers : ∀ w : Fin n, w ≠ v → height P r (center w) = height P r (center v) →
      Critical P r (center w) → D (center w))
    (split : ¬Via D (corner p) (corner t))
    (lb : level P r b = height P r (corner u)/6)
    (raised : ∀ x, level P r x = height P r (corner u)/6 →
      F x = initial P r x + if x = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} (sr : s u = s r)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧
      F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ))
    (zero : charge P s (!s r) = 0) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (connected : ConnectedSide (fun g => s g = !s r)) : False := by
  classical
  let d := height P r (corner u)/6
  obtain ⟨_,band,_,uh,vh⟩ := two_thirds_trace P r two
  have vHeight : height P r (center v) = 6*d+4 := by dsimp [d]; omega
  have ur := two.corner_ne_root P r
  have pos : 0 < d := by
    obtain ⟨x,_,small⟩ := lower_incident_center P r ur
    omega
  obtain ⟨_,_,pureB,_,_,_⟩ := raised_junction_shore P r data ur c proper ij two.fan.2.1 lb raised unit cut
  obtain ⟨H,hist,_,fixed,hi,hcut,_⟩ := raised_far_rollback_cut P r data c proper ij two lb raised unit cut
  have same : (fun q : Face G => if q = u then s r else s q) = s := by
    funext q
    by_cases qu : q = u
    · simpa [qu] using sr.symm
    · simp [qu]
  rw [same] at hcut
  have transfer (g : Face G) (opp : s g = !s r) (x : Fin n) (xg : x ∈ g.val) (hx : H x = (d : ℚ)) :
      F x = (d : ℚ) := by
    by_cases above : d < level P r x
    · exact (hi x above).trans hx
    have xl : level P r x = d := by
      have equal := (fixed x (by omega)).symm.trans hx
      exact_mod_cast (show (level P r x : ℚ) = d from equal)
    have different : x ≠ b := by
      rintro rfl
      have bad := (pureB g xg).symm.trans opp
      rw [sr] at bad
      cases side : s r <;> simp [side] at bad
    rw [raised x xl,if_neg different,add_zero,initial,xl]
  have fixedZero (x : Fin n) (hx : level P r x = 0) : H x = 0 := by
    rw [fixed x (by omega),initial,hx,Nat.cast_zero]
  obtain ⟨a,g,as,gs,A,B⟩ := common_upper_peak_contacts P r c proper ij ir jr up ut hist (s := s) stop
    le_rfl (threshold := height P r (center v)) vHeight.le sq pos unit
    (common_unit_inward P r le_rfl hi unit) fixedZero hcut transfer zero yes no separated noThree
  have high (q : Face G) (opp : s q = !s r) : height P r (center v) < height P r (corner q) := by
    have bound := common_upper_nonroot_corner P r c proper ij hist hcut opp
    omega
  have path := shore_above_two_thirds P r two (sr ▸ pureB) high higher peers (connected a as g gs)
  have lift {x y : Site G} (h : Via (fun z => height P r (center v) < height P r z) x y) : Via D x y :=
    ⟨higher _ h.1,h.2.mono (fun _ _ e => ⟨e.1,higher _ e.2.1,higher _ e.2.2⟩)⟩
  exact split (transVia (lift A) (transVia path (lift B)))

#print axioms no_raised_junction_bond_on_root
end HeZhang.FacialMap.Sphere.Branch222
