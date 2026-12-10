import HeZhangSphere.Takeover222CompleteOuterRise

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem StrandSlots.slot_lower {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r q dest slot) {j : ℕ} {e : Edge G} (hit : slot j = some e) :
    height P r (corner q)/6 ≤ j := by
  induction plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | @extend q p b w dest slot a move old atB aq rest ih =>
    have step := move.rise
    by_cases eq : j = height P r (corner q)/6
    · omega
    · have restHit : slot j = some e := by simpa [eq] using hit
      have lower := ih restHit
      omega

private theorem StrandSlots.first_of_nonempty {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r q dest slot) {j : ℕ} {e : Edge G} (hit : slot j = some e) :
    ∃ (p : Face G) (b w : Fin n) (old : Edge G),
      Inward P r q p b w ∧ Strand P r p dest ∧
      selected P r old ∧ atVertex b old ∧ slot (height P r (corner q)/6) = some old := by
  cases plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | extend move old atB face rest => exact ⟨_,_,_,_,move,rest.route P r,old,atB,by simp⟩

/-- The repaired potential evaluated at the black endpoint of an
original selected edge. -/
def blackEndpointValue (F : Fin n → ℚ) (e : Edge G) : ℚ :=
  if P.part (src G e) then F (dst G e) else F (src G e)

theorem blackEndpointValue_at {F : Fin n → ℚ} {e : Edge G} {b : Fin n}
    (atB : atVertex b e) (black : P.part b = false) :
    blackEndpointValue P F e = F b := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases atB with rfl|rfl
  · simp [blackEndpointValue,black]
  · have white : P.part (src G e) = true := by
      simpa [black] using P.cross _ _ (G.symmetric _ _ adj)
    simp [blackEndpointValue,white]

/-- If each inward rhombus is flat across its central edge and each
intermediate rim raises the potential by one, its withdrawn black
endpoints strictly increase along the recorded strand. -/
theorem StrandSlots.strict_potential_rise
    {q p : Face G} {slot : ℕ → Option (Edge G)} (plan : StrandSlots P r q (corner p) slot)
    {F : Fin n → ℚ} {k : ℕ}
    (flat : ∀ {a t : Face G} {b w : Fin n}, Inward P r a t b w →
      Strand P r t (corner p) → F b = F w)
    (rise : ∀ {a q t : Face G} {b w x z : Fin n}, Inward P r a q b w → Inward P r q t x z →
      Strand P r q (corner p) → 6*(k+1) ≤ height P r (corner q) → F x = F w+1)
    {i j : ℕ} (below : k ≤ i) (above : i < j)
    {a b : Edge G} (left : slot i = some a) (right : slot j = some b) :
    blackEndpointValue P F a < blackEndpointValue P F b := by
  generalize eq : corner p = dest at plan
  induction plan generalizing i j a b with
  | peak | blackEnd | whiteEnd => simp at left
  | @extend q t x w dest slot e move old atX eqQ rest ih =>
    subst dest
    let qIndex := height P r (corner q)/6
    have moveRise := move.rise
    have tailIndex : height P r (corner t)/6 = qIndex+1 := by dsimp [qIndex]; omega
    by_cases iHead : i = qIndex
    · have aHead : e = a := Option.some.inj (by simpa [qIndex,iHead] using left)
      have jTail : j ≠ qIndex := by omega
      have bTail : slot j = some b := by simpa [qIndex,jTail] using right
      obtain ⟨u,y,z,d,next,last,_,atY,start⟩ := rest.first_of_nonempty P r bTail
      have high : 6*(k+1) ≤ height P r (corner t) := by omega
      have nextRise := rise move next (rest.route P r) high
      have same := flat move (rest.route P r)
      have dAbove : blackEndpointValue P F a < blackEndpointValue P F d := by
        rw [←aHead,blackEndpointValue_at P atX move.start.black,blackEndpointValue_at P atY next.start.black]
        linarith
      have jLower := rest.slot_lower P r bTail
      rcases eq_or_lt_of_le jLower with h|h
      · have eqEdge : d = b := Option.some.inj (start.symm.trans (h.symm ▸ bTail))
        simpa [eqEdge] using dAbove
      · apply dAbove.trans
        apply ih (i := height P r (corner t)/6) (j := j) (a := d) (b := b) <;>
          first | exact start | exact bTail | exact rfl | exact h | omega
    · have aTail : slot i = some a := by simpa [qIndex,iHead] using left
      have iLower := rest.slot_lower P r aTail
      have jTail : j ≠ qIndex := by omega
      have bTail : slot j = some b := by simpa [qIndex,jTail] using right
      apply ih <;> first | exact aTail | exact bTail | exact rfl | exact below | exact above

theorem StrandSlots.slot_face_color
    {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)} (plan : StrandSlots P r q dest slot)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {j : ℕ} {e : Edge G} (hit : slot j = some e) :
    ∃ g ∈ sides e, c g = c q := by
  induction plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | @extend q p b w dest slot a move old atB aq rest ih =>
    by_cases eq : j = height P r (corner q)/6
    · have same : a = e := Option.some.inj (by simpa [eq] using hit)
      exact ⟨q,same ▸ aq,rfl⟩
    · have next : slot j = some e := by simpa [eq] using hit
      obtain ⟨g,gs,col⟩ := ih next
      exact ⟨g,gs,col.trans (move.same_color P r c proper).symm⟩

/-- Restrict the same comparison to a chosen strand and to rim steps
no higher than the larger of the two compared bands. -/
theorem StrandSlots.strict_potential_rise_with_condition
    {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)} (plan : StrandSlots P r q dest slot)
    {F : Fin n → ℚ} {k top : ℕ} {permits : Face G → Prop}
    (start : permits q)
    (keeps : ∀ {a t : Face G} {b w : Fin n}, Inward P r a t b w → permits a → permits t)
    (flat : ∀ {a t : Face G} {b w : Fin n}, Inward P r a t b w →
      permits a → Strand P r t dest → F b = F w)
    (rise : ∀ {a q t : Face G} {b w x z : Fin n}, Inward P r a q b w → Inward P r q t x z →
      Strand P r q dest → 6*(k+1) ≤ height P r (corner q) →
      height P r (corner q)/6 ≤ top → F x = F w+1)
    {i j : ℕ} (below : k ≤ i) (above : i < j) (atMost : j ≤ top)
    {a b : Edge G} (left : slot i = some a) (right : slot j = some b) :
    blackEndpointValue P F a < blackEndpointValue P F b := by
  induction plan generalizing i j a b with
  | peak | blackEnd | whiteEnd => simp at left
  | @extend q t x w dest slot e move old atX eqQ rest ih =>
    let qIndex := height P r (corner q)/6
    have moveRise := move.rise
    have tailIndex : height P r (corner t)/6 = qIndex+1 := by dsimp [qIndex]; omega
    have permitsT := keeps move start
    by_cases iHead : i = qIndex
    · have aHead : e = a := Option.some.inj (by simpa [qIndex,iHead] using left)
      have jTail : j ≠ qIndex := by omega
      have bTail : slot j = some b := by simpa [qIndex,jTail] using right
      obtain ⟨u,y,z,d,next,last,_,atY,headAt⟩ := rest.first_of_nonempty P r bTail
      have high : 6*(k+1) ≤ height P r (corner t) := by omega
      have jLower := rest.slot_lower P r bTail
      have nextRise := rise move next (rest.route P r) high (jLower.trans atMost)
      have same := flat move start (rest.route P r)
      have dAbove : blackEndpointValue P F a < blackEndpointValue P F d := by
        rw [←aHead,blackEndpointValue_at P atX move.start.black,blackEndpointValue_at P atY next.start.black]
        linarith
      rcases eq_or_lt_of_le jLower with h|h
      · have eqEdge : d = b := Option.some.inj (headAt.symm.trans (h.symm ▸ bTail))
        simpa [eqEdge] using dAbove
      · apply dAbove.trans
        apply ih (i := height P r (corner t)/6) (j := j) (a := d) (b := b) <;>
          first | exact headAt | exact bTail | exact h | exact permitsT | exact atMost | exact @flat | exact @rise | omega
    · have aTail : slot i = some a := by simpa [qIndex,iHead] using left
      have iLower := rest.slot_lower P r aTail
      have jTail : j ≠ qIndex := by omega
      have bTail : slot j = some b := by simpa [qIndex,jTail] using right
      apply ih (i := i) (j := j) (a := a) (b := b) <;>
        first | exact aTail | exact bTail | exact below | exact above | exact permitsT | exact atMost | exact @flat | exact @rise

#print axioms StrandSlots.strict_potential_rise
#print axioms StrandSlots.strict_potential_rise_with_condition

end HeZhang.FacialMap.Sphere.Branch222
