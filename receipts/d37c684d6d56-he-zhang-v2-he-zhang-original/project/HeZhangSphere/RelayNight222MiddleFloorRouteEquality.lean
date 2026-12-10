import HeZhangSphere.RelayNight222MiddleFloorWhitePropagation

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem relayNight222_regular_high_black {q : Face G} {b : Fin n}
    (regular : arity P r q = 1) (wedge : HighWedge P r q b) :
    ∀ x ∈ q.val, P.part x = false → height P r (corner q) < height P r (center x) → x = b := by
  intro x xq black high
  by_contra different
  have all := (caps P r q).1
  rw [regular_high_wedge_no_high_white P r regular wedge] at all
  have xb := (high_mem P r).mpr ⟨xq,black,high⟩
  have bb := (high_mem P r).mpr ⟨wedge.onFace,wedge.black,wedge.high⟩
  have len := packing_length [x,b] (highs P r q false) (by simp [different]) (by simp [xb,bb])
  simp only [List.length_nil,List.length_cons] at all len
  unfold arity at regular
  omega

theorem relayNight222_wedge_regular_of_positive_corner
    (none : saddles P r = ∅) {q : Face G} {b : Fin n}
    (up : 0 < height P r (corner q)) (wedge : HighWedge P r q b) :
    arity P r q = 1 := by
  classical
  have qr : q ≠ r := by intro eq; rw [eq,root_height] at up; omega
  by_contra ne
  by_cases zero : arity P r q = 0
  · exact Nat.lt_asymm wedge.high (zero_arity_centers P r qr zero b wedge.onFace)
  · have mem : q ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    simp [none] at mem

/-- Two recorded moves at the same layer of an original seed strand
have the same departure, arrival and endpoint vertices. -/
theorem RelayNight222StrandOrigin.same_layer
    (none : saddles P r = ∅)
    {dest dest' : Site G} {seed a g a' g' : Face G} {b x b' x' : Fin n}
    {first : Inward P r a g b x} {second : Inward P r a' g' b' x'}
    (pre : RelayNight222StrandOrigin P r dest first seed)
    (other : RelayNight222StrandOrigin P r dest' second seed)
    (positive : 0 < height P r (corner seed))
    (equalHeight : height P r (corner a) = height P r (corner a')) :
    a = a' ∧ g = g' ∧ b = b' ∧ x = x' := by
  have compatible {q s t : Face G} {j y l z : Fin n}
      (f : Inward P r q s j y) (d : Inward P r q t l z)
      (pos : 0 < height P r (corner q)) : s = t ∧ j = l ∧ y = z := by
    have reg := relayNight222_wedge_regular_of_positive_corner P r none pos f.start
    have eq := relayNight222_regular_high_black P r reg f.start l d.start.onFace d.start.black d.start.high
    subst l
    obtain ⟨eq1,eq2⟩ := f.deterministic P r d
    exact ⟨eq1,rfl,eq2⟩
  induction pre with
  | atSeed tail =>
    cases other with
    | atSeed tail' =>
      obtain ⟨e₁,e₂,e₃⟩ := compatible first second positive
      exact ⟨rfl,e₁,e₂,e₃⟩
    | after move rest =>
      have lower := rest.seed_height_le P r
      have rise := move.rise
      omega
  | after move rest ih =>
    cases other with
    | atSeed tail' =>
      have lower := rest.seed_height_le P r
      have rise := move.rise
      omega
    | after move' rest' =>
      obtain ⟨rfl,_,_⟩ := compatible move move' positive
      exact ih rest' (by have := move.rise; omega)

#print axioms relayNight222_regular_high_black
#print axioms RelayNight222StrandOrigin.same_layer

end HeZhang.FacialMap.Sphere.Branch222
