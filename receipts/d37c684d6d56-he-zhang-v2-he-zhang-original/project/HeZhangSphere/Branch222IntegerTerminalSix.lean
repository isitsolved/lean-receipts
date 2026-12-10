import HeZhangSphere.Branch222IntegerTerminalCap
import HeZhangSphere.Branch330Peer

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Branch330 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem negative_exceptional_tip_two_whites {s : Face G → Bool} {q : Face G}
    (zero : charge P s (!s r) = 0) {b : Fin n}
    (bq : b ∈ q.val) (black : P.part b = false) (pure : Strict s (!s r) b)
    (neg : charge P (fun g => if g = q then s r else s g) (!s r) = -1) :
    ∃ x y : Fin n, x ≠ y ∧ x ∈ q.val ∧ y ∈ q.val ∧ P.part x = true ∧ P.part y = true ∧
      Strict s (!s r) x ∧ Strict s (!s r) y := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  let W := Finset.univ.filter (fun x : Fin n => x ∈ q.val ∧ P.part x = true ∧ Strict s (!s r) x)
  let B := Finset.univ.filter (fun x : Fin n => x ∈ q.val ∧ P.part x = false ∧ Strict s (!s r) x)
  have strict (x : Fin n) : Strict S (!s r) x ↔ Strict s (!s r) x ∧ x ∉ q.val := by
    constructor
    · intro h
      have no : x ∉ q.val := by
        intro xq
        have bad : s r = !s r := by simpa [S] using h q xq
        cases c : s r <;> simp [c] at bad
      exact ⟨fun g xg => by simpa [S,show g ≠ q from fun e => no (e ▸ xg)] using h g xg,no⟩
    · rintro ⟨h,no⟩ g xg
      simpa [S,show g ≠ q from fun e => no (e ▸ xg)] using h g xg
  have point (x : Fin n) :
      (if Strict s (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) =
      (if Strict S (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) +
        (if x ∈ W then 1 else 0) - (if x ∈ B then 1 else 0) := by
    cases col : P.part x <;> by_cases h : Strict s (!s r) x <;> by_cases m : x ∈ q.val <;>
      simp [strict,col,h,m,W,B]
  have z := zero
  unfold charge at z
  simp_rw [point,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at z
  change charge P S (!s r) + (W.card : ℤ) - (B.card : ℤ) = 0 at z
  change charge P S (!s r) = -1 at neg
  have hb : 0 < B.card := Finset.card_pos.mpr ⟨b,by simp [B,bq,black,pure]⟩
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
  obtain ⟨xq,xw,xs⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨yq,yw,ys⟩ := (Finset.mem_filter.mp hy).2
  exact ⟨x,y,xy,xq,yq,xw,yw,xs,ys⟩

private theorem raised_ear_high_neighbors {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) {p v : Face G} {b w : Fin n}
    (fan : Fan P r p b) (arr : Arrival P r p b v w)
    (ph : height P r (corner p) = 6*h) (vSide : s v = !s r) :
    ∃ x y : Fin n, x ≠ y ∧ x ∈ G.neighbors w ∧ y ∈ G.neighbors w ∧
      highShore P r s h x = true ∧ highShore P r s h y = true := by
  classical
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp v.property) arr.wedge.1
  have xa := touch_adj (List.mem_toFinset.mp v.property) tx
  have ya := touch_adj (List.mem_toFinset.mp v.property) ty
  have high {z : Fin n} (touch : Touch v.val w z) (adj : z ∈ G.neighbors w) :
      highShore P r s h z = true := by
    have zv := (touch_ends touch).2
    have zb : z ≠ b := fun e => arr.leftNew (e ▸ zv)
    have lev := (arrival_levels P r fan arr).2.2.2 z adj zb
    rw [ph] at lev
    have gt : h < level P r z := by omega
    exact decide_eq_true ⟨gt,vSide ▸ strict_off_level cut gt.ne' zv⟩
  exact ⟨x,y,xy,xa,ya,high tx xa,high ty ya⟩

private theorem high_centroid_above {w x : Fin n} {h}
    (wh : level P r w = h) (xh : h < level P r x) :
    height P r (center w) < height P r (center x) := by
  unfold level at wh xh
  omega

/-- A six-edge high shore cannot contain both upper corners of a
two-thirds saddle when the distinct selected white ear is on the
same threshold and has two high neighbors. -/
theorem no_six_peer_fractional {s : Face G → Bool} {h : ℕ}
    (faceHits : ∀ g : Face G, s g = !s r → ∃ x ∈ g.val, highShore P r s h x = true)
    (six : boundaryLength (G := G) (highShore P r s h) = 6)
    (outside : ∃ x, highShore P r s h x = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {p q : Face G} {b w peer : Fin n} (fr : TwoThirds P r p b w q)
    (ww : P.part w = true) (wh : level P r w = h)
    (pw : P.part peer = true) (ph : level P r peer = h) (diff : w ≠ peer)
    (peerNeighbors : ∃ x y : Fin n, x ≠ y ∧ x ∈ G.neighbors peer ∧ y ∈ G.neighbors peer ∧
      highShore P r s h x = true ∧ highShore P r s h y = true)
    (on : ∀ g : Face G, b ∈ g.val → w ∈ g.val → s g = !s r) : False := by
  classical
  let R := highShore P r s h
  let D (v : Site G) := height P r (center w) < height P r v ∨ v = center peer
  have cen {x : Fin n} (hx : R x = true) : D (center x) :=
    Or.inl (high_centroid_above P r wh (of_decide_eq_true hx).1)
  have peerHi : height P r (center w) ≤ height P r (center peer) := by
    have wmod := height_mod P r (center w)
    have pmod := height_mod P r (center peer)
    simp [phase,ww,pw] at wmod pmod
    unfold level at wh ph
    omega
  have connect {x y : Fin n} (xH : R x = true) (yH : R y = true) : Via D (center x) (center y) := by
    by_cases conn : (Disk.shoreGraph G R).Preconnected
    · obtain ⟨walk⟩ := conn ⟨x,xH⟩ ⟨y,yH⟩
      have go {a c : {v : Fin n // R v = true}} (walk : (Disk.shoreGraph G R).Walk a c) :
          Via D (center a.val) (center c.val) := by
        induction walk with
        | @nil a => exact ⟨cen a.property,.refl⟩
        | @cons a b c edge _ ih =>
          exact ⟨cen a.property,(Relation.ReflTransGen.single
            ⟨.across edge,cen a.property,cen b.property⟩).trans ih.2⟩
      exact go walk
    · rcases Disk.six_components R (show boundaryLength (G := G) R ≤ 6 from six.le) outside conn with two|three
      · obtain ⟨a,c,ac,pa,pc,aH,cH⟩ := peerNeighbors
        have all (v : Fin n) (hv : R v = true) : v = a ∨ v = c := by
          have pair : ({a,c} : Finset (Fin n)) ⊆ vertices R := by
            intro z hz
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.elim (· ▸ aH) (· ▸ cH)⟩
          have eq := Finset.eq_of_subset_of_card_le pair (by rw [Finset.card_pair ac,two])
          have m : v ∈ vertices R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
          simpa [←eq] using m
        have across (v : Fin n) (hv : R v = true) : v ∈ G.neighbors peer :=
          (all v hv).elim (· ▸ pa) (· ▸ pc)
        exact ⟨cen xH,(Relation.ReflTransGen.single
          ⟨.across (G.symmetric _ _ (across x xH)),cen xH,Or.inr rfl⟩).tail
            ⟨.across (across y yH),Or.inr rfl,cen yH⟩⟩
      · exact False.elim (noThree three)
  obtain ⟨i,j,ne,bi,wi,bj,wj⟩ := edge_faces fr.across
  have high {g : Face G} (bg : b ∈ g.val) (wg : w ∈ g.val) : D (corner g) := by
    have bo := fr.fan.2.2 g bg (fun e => fr.outside (e ▸ wg))
    have bounds := two_thirds_trace P r fr
    obtain ⟨_,_,_,pk,hw⟩ := bounds
    exact Or.inl (by omega)
  obtain ⟨x,xi,xH⟩ := faceHits i (on i bi wi)
  obtain ⟨y,yj,yH⟩ := faceHits j (on j bj wj)
  have path : Via D (corner i) (corner j) :=
    ⟨high bi wi,((Relation.ReflTransGen.single ⟨.out xi,high bi wi,cen xH⟩).trans
      (connect xH yH).2).tail ⟨.back yj,cen yH,high bj wj⟩⟩
  have split := two_thirds_split_with_peer P r fr diff peerHi
  rcases two_thirds_sides P r fr ne bi wi bj wj with ⟨l,r'⟩|⟨l,r'⟩
  · exact split (l.symm ▸ r'.symm ▸ path)
  · exact split (l.symm ▸ r'.symm ▸ via_symm path)

theorem terminal_root_white_fixed {k t f} (rep : Repaired P r k t f) {v : Fin n}
    (vr : v ∈ r.val) (white : P.part v = true) : f v = 0 := by
  have rad := height_of_radius P r vr
  have lv : level P r v = 0 := by
    simp [phase,white,root_height] at rad
    unfold level
    omega
  have init : Branch411.initial P r v = 0 := by simp [Branch411.initial,lv]
  rcases rep.band P r 0 with none|⟨p,q,u,z,fan,arr,lu,lz,changed⟩
  · exact (none v lv).trans init
  have up := (arrival_levels P r fan arr).1
  have pmod := height_mod P r (corner p)
  simp only [phase] at pmod
  have pr : p = r := by
    by_contra ne
    obtain ⟨_,_,lt⟩ := lower_incident_center P r ne
    omega
  have vu : v ≠ u := fun eq => by simp [eq,fan.1] at white
  have vz : v ≠ z := fun eq => arr.leftOld (pr ▸ (eq ▸ vr))
  simpa [vu,vz,init] using changed v lv

/-- The negative restored width-six obstruction below the unique
integer terminal is impossible. If an exterior neighbor stayed at the
threshold it would give the forbidden peer connection at a fractional
saddle. Otherwise the four actual low centroids reduce the width to
four while leaving both shores larger than square caps. -/
theorem no_negative_restored_six_of_covered
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t))
    (zero : charge P s (!s r) = 0)
    (neg : charge P (fun g => if g = q then s r else s g) (!s r) = -1)
    (faces : let S (g : Face G) := if g = q then s r else s g
      ∀ g, S g = !S r → ∃ v ∈ g.val, highShore P r S (j+1) v = true)
    (six : boundaryLength (G := G) (highShore P r (fun g => if g = q then s r else s g) (j+1)) = 6) :
    False := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  let R := highShore P r S (j+1)
  have root : S r = s r := by simp [S]
  have oldCut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have sameR : R = highShore P r s (j+1) := restored_high_same P r qh
  have rPure {x : Fin n} (hx : R x = true) : Strict s (!s r) x := (of_decide_eq_true (sameR ▸ hx)).2
  obtain ⟨v,b,w,fb,ar,pb,pw,_⟩ := exceptional_tip_next P r rep cut qh opp late
  have vq : v ≠ q := fun e => by have rise := ar.unitRise; rw [e] at rise; omega
  have vs : S v = !S r := by simpa [S,root,vq] using pw v ar.wedge.1
  have hB := (arrival_levels P r fb ar).1
  have hW := (arrival_levels P r fb ar).2.1
  rw [qh] at hB hW
  have hb : level P r b = j+1 := by omega
  have hw : level P r w = j+1 := by omega
  have peer := raised_ear_high_neighbors P r oldCut fb ar qh vs
  obtain ⟨x,y,xy,xq,yq,xw,yw,xs,ys⟩ := negative_exceptional_tip_two_whites P r zero fb.2.1 fb.1 pb neg
  have xLev := exceptional_white_level P r rep cut qh opp xq xw xs
  have yLev := exceptional_white_level P r rep cut qh opp yq yw ys
  have xb := exceptional_white_touches_raised_black P r rep cut qh opp xq xw xs fb
  have yb := exceptional_white_touches_raised_black P r rep cut qh opp yq yw ys fb
  obtain ⟨a,xa,aq⟩ := terminal_exterior_neighbor xq
  obtain ⟨c,yc,cq⟩ := terminal_exterior_neighbor yq
  have whites := face_whites P r
  obtain ⟨d,dm⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
  obtain ⟨dr,dw⟩ := List.mem_filter.mp dm
  have base : Strict s (s r) d := rep.low_shore P r j s cut d (by
    rw [terminal_root_white_fixed P r rep dr dw]
    positivity)
  have dOut : R d = false := by
    cases h : R d
    · rfl
    · have bad := rPure h r dr
      cases c : s r <;> simp [c] at bad
  have exteriorHigh {e e' : Fin n} (eq : e ∈ q.val) (ew : P.part e = true)
      (eh : level P r e = j+1) (ps : Strict s (!s r) e)
      (adj : e' ∈ G.neighbors e) (ex : e' ∉ q.val) : R e' = true := by
    rcases exceptional_external_high_or_fractional P r oldCut qh eq ew eh ps adj ex with hi|⟨p,fr⟩
    · exact hi
    have ne : e ≠ w := fun z => ar.leftOld (z ▸ eq)
    have on (g : Face G) (eg : e' ∈ g.val) (eg' : e ∈ g.val) : S g = !S r := by
      have gq : g ≠ q := fun z => ex (z ▸ eg)
      simpa [root,S,gq] using ps g eg'
    exact False.elim (no_six_peer_fractional P r faces
      six ⟨d,dOut⟩ noThree fr ew eh ar.wedge.2.1 hw ne peer on)
  have aH := exteriorHigh xq xw xLev xs xa aq
  have cH := exteriorHigh yq yw yLev ys yc cq
  have off {v : Fin n} (l : level P r v = j+1) : R v = false := by
    simp [R,highShore,highPart,l]
  let R₁ := Disk.adjoin R w
  let R₂ := Disk.adjoin R₁ b
  let R₃ := Disk.adjoin R₂ x
  let R₄ := Disk.adjoin R₃ y
  have bw : b ≠ w := unequal G (dartOf G ar.across)
  have xw' : x ≠ w := fun e => ar.leftOld (e ▸ xq)
  have yw' : y ≠ w := fun e => ar.leftOld (e ▸ yq)
  have xb' : x ≠ b := fun e => by simp [e,fb.1] at xw
  have yb' : y ≠ b := fun e => by simp [e,fb.1] at yw
  have nb : R₁ b = false := by simp [R₁,Disk.adjoin,off hb,bw]
  have nx : R₂ x = false := by simp [R₂,R₁,Disk.adjoin,off xLev,xb',xw']
  have ny : R₃ y = false := by simp [R₃,R₂,R₁,Disk.adjoin,off yLev,yb',yw',xy.symm]
  obtain ⟨a₀,b₀,ab₀,wa₀,wb₀,ha₀,hb₀⟩ := peer
  have degreeW : 2 ≤ Disk.inwardDegree G R w := terminal_two_inward wa₀ wb₀ ab₀ ha₀ hb₀
  have degreeB : 1 ≤ Disk.inwardDegree G R₁ b :=
    Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ar.across,by simp [R₁,Disk.adjoin]⟩⟩
  have degreeX : 2 ≤ Disk.inwardDegree G R₂ x := terminal_two_inward xb xa
    (fun e => aq (e ▸ fb.2.1)) (by simp [R₂,Disk.adjoin]) (by simp [R₂,R₁,Disk.adjoin,aH])
  have degreeY : 2 ≤ Disk.inwardDegree G R₃ y := terminal_two_inward yb yc
    (fun e => cq (e ▸ fb.2.1)) (by simp [R₃,R₂,Disk.adjoin]) (by simp [R₃,R₂,R₁,Disk.adjoin,cH])
  have width₁ := Disk.adjoin_perimeter (G := G) R w (off hw)
  have width₂ := Disk.adjoin_perimeter (G := G) R₁ b nb
  have width₃ := Disk.adjoin_perimeter (G := G) R₂ x nx
  have width₄ := Disk.adjoin_perimeter (G := G) R₃ y ny
  change boundaryLength (G := G) R₁ + _ = _ at width₁
  change boundaryLength (G := G) R₂ + _ = _ at width₂
  change boundaryLength (G := G) R₃ + _ = _ at width₃
  change boundaryLength (G := G) R₄ + _ = _ at width₄
  change boundaryLength (G := G) R = 6 at six
  have bound : boundaryLength (G := G) R₄ ≤ 4 := by omega
  have low₀ : 2 ≤ (vertices R).card := by
    exact Finset.one_lt_card.mpr ⟨a₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha₀⟩,
      b₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb₀⟩,ab₀⟩
  have count₁ : (vertices R₁).card = (vertices R).card+1 := Disk.adjoin_vertices (off hw)
  have count₂ : (vertices R₂).card = (vertices R₁).card+1 := Disk.adjoin_vertices nb
  have count₃ : (vertices R₃).card = (vertices R₂).card+1 := Disk.adjoin_vertices nx
  have count₄ : (vertices R₄).card = (vertices R₃).card+1 := Disk.adjoin_vertices ny
  have big₄ : 4 < (vertices R₄).card := by omega
  have pure₄ {v : Fin n} (h : R₄ v = true) : Strict s (!s r) v := by
    simp only [R₄,R₃,R₂,R₁,Disk.adjoin,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (((h|rfl)|rfl)|rfl)|rfl
    · exact rPure h
    · exact pw
    · exact pb
    · exact xs
    · exact ys
  have complement : vertices (fun v => !pureShore s (!s r) v) ⊆ vertices (fun v => !R₄ v) := by
    intro v h
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have no := (Finset.mem_filter.mp h).2
    cases i : R₄ v
    · simp [i]
    · have yes : pureShore s (!s r) v = true := decide_eq_true (pure₄ i)
      simp [yes] at no
  have outside := (root_anchor_outside P r sq dr dw base).trans_le (Finset.card_le_card complement)
  have aLarge : largeShore R₄ := Disk.large_of_card (by omega)
  have bLarge : largeShore (fun v => !R₄ v) := Disk.large_of_card (by omega)
  obtain ⟨i,_,inI,_,_⟩ := aLarge
  obtain ⟨e,_,outE,_,_⟩ := bLarge
  have min := at_least_three_crossings (G := G) R₄ ⟨i,inI⟩ ⟨e,by simpa using outE⟩
  have rw₄ : boundaryLength (G := G) R₄ = 4 := by
    by_contra ne
    exact noThree ⟨R₄,by omega,Disk.large_of_card (by omega),Disk.large_of_card (by omega)⟩
  obtain ⟨g,sqg,cap|cap⟩ := Disk.square_cap_of_four_of_separation rw₄ (by omega) (by omega) separated noThree
  · rw [cap,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1,sqg] at big₄
    omega
  · rw [cap,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1,sqg] at outside
    omega

theorem no_negative_restored_six
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {k t f} (rep : Repaired P r k t f) (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t)) (zero : charge P s (!s r) = 0)
    (neg : charge P (fun g => if g = q then s r else s g) (!s r) = -1)
    (six : boundaryLength (G := G) (highShore P r (fun g => if g = q then s r else s g) (j+1)) = 6) : False := by
  have oldCut := restore_band P r rep cut qh opp
  have covered := positive_initial_high_faces P r oldCut (repaired_unit_initial_positive P r rep unit)
  exact no_negative_restored_six_of_covered P r sq separated noThree rep cut qh opp late zero neg
    (fun g => (covered g).1) six

theorem isolated_integer_only_nine
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (j k : ℕ) (f : Fin n → ℚ) (s : Face G → Bool) (p q : Face G) (u z : Fin n),
        Repaired P r k t f ∧ MissedLevel (G := G) f j s ∧
        6*(j+1) < height P r (corner t) ∧ height P r (corner q) = 6*(j+1) ∧
        Fan P r p u ∧ Arrival P r p u q z ∧ s q = !s r ∧
        (∀ g, occupancyQ P f g = 1) ∧ 2 ≤ Branch330.shoreCount s (!s r) A ∧
        (∀ b, charge P s b = 0) ∧
        let S (g : Face G) := if g = q then s r else s g
        BoundaryAt S (level P r) (j+1) ∧ charge P S (!S r) = -1 ∧
          boundaryLength (G := G) (highShore P r S (j+1)) = 9 ∧ (lowWhites P r S (j+1)).card = 2 := by
  classical
  by_cases three : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)
  · obtain ⟨R,w,a,b⟩ := three
    exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R w a b)
  rcases isolated_integer_negative_terminal P r part ac bc cc qa qb qc ra sq separated sd unique with
    done|⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,zero,oldCut,neg,width⟩
  · exact Or.inl done
  rcases width with ⟨six,_⟩|⟨nine,ears⟩
  · have ns : charge P (fun g => if g = q then s r else s g) (!s r) = -1 := by simpa using neg
    exact False.elim (no_negative_restored_six P r sq separated three rep unit cut qh opp late (zero _) ns six)
  · exact Or.inr ⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,zero,oldCut,neg,nine,ears⟩

#print axioms isolated_integer_only_nine
#print axioms no_negative_restored_six
#print axioms no_negative_restored_six_of_covered
#print axioms no_six_peer_fractional

end HeZhang.FacialMap.Sphere.Branch222
