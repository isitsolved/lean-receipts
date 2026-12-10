import HeZhangSphere.Branch330Peaks
import HeZhangSphere.Branch411Transfer

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem two_low_blacks {q : Face G} {x y : Fin n}
    (xy : x ≠ y) (xq : x ∈ q.val) (yq : y ∈ q.val) (bx : P.part x = false) (by' : P.part y = false)
    (hx : height P r (center x) < height P r (corner q))
    (hy : height P r (center y) < height P r (corner q)) :
    ∃ dest, Strand P r q dest := by
  by_cases zero : arity P r q = 0
  · exact ⟨_,.peak zero⟩
  have nd := (G.facial _ (List.mem_toFinset.mp q.property)).1
  have lowx : x ∈ lows P r q false := by simp [lows,below,bx,xq,hx]
  have lowy : y ∈ lows P r q false := by simp [lows,below,by',yq,hy]
  have two := packing_length [x,y] (lows P r q false) (by simp [xy]) (by simp [lowx,lowy])
  have subset {u} (hu : u ∈ lows P r q true) : u ∈ q.val.filter P.part := by
    simp [lows] at hu; simp [hu.1,hu.2.1]
  have cap := packing_length _ _ (nd.filter (fun x => (P.part x == true) && below P r q x)) (fun _ => @subset _)
  change (lows P r q true).length ≤ (q.val.filter P.part).length at cap
  have white := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_cons,List.length_nil] at two
  unfold arity at zero
  have lenW : (lows P r q true).length = (q.val.filter P.part).length := by omega
  have lowWhite {w} (wq : w ∈ q.val) (cw : P.part w = true) :
      height P r (center w) < height P r (corner q) := by
    have sub : (lows P r q true).toFinset ⊆ (q.val.filter P.part).toFinset :=
      fun _ hw => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hw))
    have eq := Finset.eq_of_subset_of_card_le sub (by
      have lowND : (lows P r q true).Nodup := nd.filter _
      rw [List.toFinset_card_of_nodup (nd.filter P.part),List.toFinset_card_of_nodup lowND]
      exact lenW.ge)
    have hw : w ∈ (q.val.filter P.part).toFinset := by simp [wq,cw]
    rw [←eq] at hw
    simpa [lows,below,wq,cw] using hw
  let black := q.val.filter (fun x => !P.part x)
  have tot := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at tot
  have ex : ∃ u ∈ black, u ∉ lows P r q false := by
    classical
    apply Classical.byContradiction
    intro bad
    have incl (u : Fin n) (hu : u ∈ black) : u ∈ lows P r q false :=
      Classical.byContradiction (fun no => bad ⟨u,hu,no⟩)
    have bound := packing_length black (lows P r q false) (nd.filter _) incl
    change black.length ≤ _ at bound
    unfold black at bound
    omega
  obtain ⟨u,hu,nu⟩ := ex
  obtain ⟨uq,bu⟩ : u ∈ q.val ∧ P.part u = false := by simpa [black] using hu
  have nonLow : ¬height P r (center u) < height P r (corner q) := by simpa [lows,below,uq,bu] using nu
  have gap := height_of_radius P r uq
  simp [phase,bu] at gap
  exact wedge_strand P r ⟨bu,uq,by omega,fun w t =>
    lowWhite (touch_ends t).2 (by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),bu])⟩

/-- Both high corners of a two-thirds saddle have an actual ascent strand
(possibly of length zero) ending at a peak. -/
theorem two_thirds_strands {p b w t} (h : TwoThirds P r p b w t) :
    ∃ i j : Face G, i ≠ j ∧ b ∈ i.val ∧ w ∈ i.val ∧ b ∈ j.val ∧ w ∈ j.val ∧
      (∃ z, Strand P r i z) ∧ (∃ z, Strand P r j z) := by
  obtain ⟨i,j,ij,bi,wi,bj,wj⟩ := edge_faces h.across
  have base := height_of_radius P r h.fan.2.1
  simp [phase,h.fan.1] at base
  have white : P.part w = true := by simp [P.cross _ _ h.across,h.fan.1]
  have go {g : Face G} (bg : b ∈ g.val) (wg : w ∈ g.val) : ∃ z, Strand P r g z := by
    have gh := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
    have low {u} (tu : Touch g.val w u) : P.part u = false ∧ height P r (center u) < height P r (corner g) := by
      have adj := touch_adj (List.mem_toFinset.mp g.property) tu
      have bu : P.part u = false := by simp [P.cross _ _ adj,white]
      refine ⟨bu,?_⟩
      by_cases e : u = b
      · subst u; omega
      have ut : u ∈ t.val := by
        by_contra out
        exact e (next_white_unique h.opposite adj (G.symmetric _ _ h.across) out h.notShared)
      have ur := height_of_radius P r ut
      simp [phase,bu] at ur
      have lo := h.low
      omega
    exact two_low_blacks P r xy (touch_ends tx).2 (touch_ends ty).2 (low tx).1 (low ty).1 (low tx).2 (low ty).2
  exact ⟨i,j,ij,bi,wi,bj,wj,go bi wi,go bj wj⟩

/-- For a one-third saddle each side neighbor w of the incoming tip
either is already a fractional peak or has a first high corner, with an
actual ascent strand. The conclusion allows the shortest possible arm. -/
theorem third_entrance {q b} (h : Third P r q b) {w} (touch : Touch q.val b w) :
    CenterPeak P r w ∨ ∃ g : Face G, w ∈ g.val ∧ b ∉ g.val ∧
      height P r (corner g) = height P r (corner q)+6 ∧ ∃ z, Strand P r g z := by
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have white : P.part w = true := by simp [P.cross _ _ adj,h.black]
  have wh := height_of_radius P r (touch_ends touch).2
  have hi := h.rise w touch
  simp [phase,white] at wh
  obtain ⟨i,j,ij,bi,wi,bj,wj⟩ := edge_faces adj
  have lowNbr {u} (uw : u ∈ G.neighbors w) : P.part u = false ∧
      height P r (center u) < height P r (center w) := by
    have bu : P.part u = false := by simp [P.cross _ _ uw,white]
    refine ⟨bu,?_⟩
    obtain ⟨a,c,ne,wa,ua,wc,uc⟩ := edge_faces uw
    have meet : a = i ∨ a = j ∨ c = i ∨ c = j := by
      by_contra! no
      rcases triangle_faces wa wi wj no.1 no.2.1 ij wc with e|e|e
      · exact ne e.symm
      · exact no.2.2.1 e
      · exact no.2.2.2 e
    have shared {g : Face G} (ug : u ∈ g.val) (bg : b ∈ g.val) := height_of_radius P r ug
    rcases meet with e|e|e|e
    all_goals subst_vars
    all_goals first | (have a := shared ua bi; have f := h.flat _ bi; simp [phase,bu] at a; omega)
                    | (have a := shared ua bj; have f := h.flat _ bj; simp [phase,bu] at a; omega)
                    | (have a := shared uc bi; have f := h.flat _ bi; simp [phase,bu] at a; omega)
                    | (have a := shared uc bj; have f := h.flat _ bj; simp [phase,bu] at a; omega)
  by_cases allLow : ∀ g : Face G, w ∈ g.val → height P r (corner g) < height P r (center w)
  · exact Or.inl ⟨allLow,fun _ h => (lowNbr h).2⟩
  push_neg at allLow
  obtain ⟨g,wg,ge⟩ := allLow
  have rad := height_of_radius P r wg
  simp [phase,white] at rad
  have rise : height P r (corner g) = height P r (corner q)+6 := by omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
  have lx := lowNbr (touch_adj (List.mem_toFinset.mp g.property) tx)
  have ly := lowNbr (touch_adj (List.mem_toFinset.mp g.property) ty)
  exact Or.inr ⟨g,wg,(fun bg => by have := h.flat g bg; omega),rise,
    two_low_blacks P r xy (touch_ends tx).2 (touch_ends ty).2 lx.1 ly.1 (by omega) (by omega)⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.third_entrance
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_strands
