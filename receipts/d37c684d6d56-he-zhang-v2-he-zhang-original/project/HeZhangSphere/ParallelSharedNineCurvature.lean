import HeZhangSphere.RimSmall
import HeZhangSphere.LowEars
import HeZhangSphere.Branch411NineStartRim
import HeZhangSphere.Branch222IntegerTerminalEar

namespace HeZhang.FacialMap.Sphere.Disk

open Seam

variable {n : ℕ} {G : Map n}

/-- Edges of a path along an initial interval of a face occur in the
rotated boundary, including when the interval reaches the final vertex. -/
private theorem zip_prefix_darts {V : Type} (a : V) (l t : List V) :
    (a :: l).zip l ⊆ darts (a :: (l ++ t)) := by
  have rotation : (a :: (l ++ t)).rotateLeft 1 = l ++ t ++ [a] := by
    cases e : l ++ t with
    | nil => simp [e, List.rotateLeft]
    | cons b bs =>
      have lt : 1 < (a :: b :: bs).length := by simp
      simp [e, List.rotateLeft, Nat.mod_eq_of_lt lt]
  rw [darts, rotation, List.append_assoc]
  clear rotation
  generalize t ++ [a] = suffix
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    intro d hd
    simp only [List.zip_cons_cons, List.mem_cons, List.cons_append] at hd ⊢
    exact hd.imp id (fun h => ih b h)

private theorem same_color_path (P : Bipartition G) (a b : Fin n) (mid : List (Fin n))
    (edges : ∀ d ∈ (a :: mid ++ [b]).zip (mid ++ [b]), d.2 ∈ G.neighbors d.1) :
    P.part a = P.part b ↔ (mid.length + 1) % 2 = 0 := by
  induction mid generalizing a with
  | nil =>
    have h := P.cross a b (edges (a,b) (by simp))
    cases ha : P.part a <;> simp [ha, h]
  | cons z mid ih =>
    have step := P.cross a z (edges (a,z) (by simp))
    have tail := ih z (fun d hd => edges d (by
      simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
      exact Or.inr hd))
    simp only [List.length_cons]
    cases ha : P.part a <;> cases hb : P.part b <;> simp [ha,hb,step] at tail ⊢ <;> omega

/-- The two ends of the inside interval of a black-directed rim face
are black. The resulting sector count is odd and at most five. -/
theorem monochrome_rim_sector (P : Bipartition G) {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (black : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false)
    {f : Face G} (mixed : f ∈ mixedFaces G R) :
    sectors R f = 1 ∨ sectors R f = 3 ∨ sectors R f = 5 := by
  obtain ⟨⟨x,y⟩,d,rx,ry⟩ := mixed_iff_exit.mp mixed
  obtain ⟨os,is,verts,ds,lo,hi⟩ := arcs_of_exit count d rx ry
  have adj {p q : Fin n} (pq : (p,q) ∈ darts f.val) : q ∈ G.neighbors p :=
    dart_iff.mpr ⟨_,List.mem_toFinset.mp f.property,pq⟩
  have gate {p q : Fin n} (pq : q ∈ G.neighbors p) (yes : R p = true)
      (no : R q = false) : P.part p = false :=
    black (dartOf G pq) (mem_crossings.mpr ⟨yes,no⟩)
  have xb := gate (adj d) rx ry
  let face := (x :: y :: os) ++ is
  have rotated : (darts (y :: (os ++ is) ++ [x])).Perm (darts f.val) := by
    have rot : face.rotateLeft 1 = y :: (os ++ is) ++ [x] := by
      have lt : 1 < face.length := by simp [face]
      simp [face,List.rotateLeft, Nat.mod_eq_of_lt lt, List.append_assoc]
    rw [←rot]
    change (darts (face.rotate 1)).Perm _
    rw [rotate_darts]
    exact (List.rotate_perm _ _).trans ds
  obtain ⟨z,rest,inside⟩ : ∃ z rest, is ++ [x] = z :: rest := by
    cases is with
    | nil => exact ⟨x,[],rfl⟩
    | cons v vs => exact ⟨v,vs ++ [x],rfl⟩
  have zIn : R z = true := by
    have mem : z ∈ is ++ [x] := by rw [inside]; simp
    rcases List.mem_append.mp mem with hz|hz
    · exact hi z hz
    · simpa using (List.mem_singleton.mp hz).symm ▸ rx
  have faceEq : (y :: (os ++ is) ++ [x]) = y :: ((os ++ [z]) ++ rest) := by
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append, inside]
  have path (a : Fin n) (l : List (Fin n))
      (h : y :: ((os ++ [z]) ++ rest) = a :: (l ++ rest))
      {p q : Fin n} (inPath : (p,q) ∈ (a::l).zip l) : q ∈ G.neighbors p := by
    apply adj
    apply rotated.mem_iff.mp
    rw [faceEq,h]
    exact zip_prefix_darts _ _ _ inPath
  have last_step : ∃ u, (u,z) ∈ (y :: os ++ [z]).zip (os ++ [z]) ∧ R u = false := by
    have go (a : Fin n) (l : List (Fin n)) (ha : R a = false)
        (hl : ∀ v ∈ l, R v = false) :
        ∃ u, (u,z) ∈ (a :: l ++ [z]).zip (l ++ [z]) ∧ R u = false := by
      induction l generalizing a with
      | nil => exact ⟨a,by simp,ha⟩
      | cons v vs ih =>
        obtain ⟨u,he,hu⟩ := ih v (hl v (by simp)) (fun p hp => hl p (by simp [hp]))
        exact ⟨u,by simp only [List.cons_append,List.zip_cons_cons,List.mem_cons]; exact Or.inr he,hu⟩
    exact go y os ry lo
  obtain ⟨u,uz,ru⟩ := last_step
  have zu := G.symmetric _ _ (path y (os ++ [z]) rfl uz)
  have zb := gate zu zIn ru
  have oddOutside := (not_congr (same_color_path P y z os (fun d hd => by
    have h := zip_prefix_darts y (os ++ [z]) rest hd
    rw [←faceEq] at h
    exact dart_iff.mpr ⟨_,List.mem_toFinset.mp f.property,rotated.mem_iff.mp h⟩))).mp
      (by rw [P.cross _ _ (adj d),xb,zb]; decide)
  have sec := sectors_of_arcs verts rx ry lo hi
  have len := verts.length_eq
  simp only [List.length_append,List.length_cons] at len
  rcases (G.facial _ (List.mem_toFinset.mp f.property)).2 with q|q <;> omega

/-- Counts of mixed faces by their actual number of inside sectors. -/
def rimSectorCount (G : Map n) (R : Fin n → Bool) (k : ℕ) : ℕ :=
  ((mixedFaces G R).filter (fun f => sectors R f = k)).card

/-- The curvature of both shores of a monochromatic nine-edge bond,
expressed through the three possible sizes of an inside interval. -/
theorem monochrome_nine_curvature (P : Bipartition G) {R : Fin n → Bool}
    (nine : boundaryLength (G := G) R = 9)
    (ins : ∃ v, R v = true) (out : ∃ v, R v = false)
    (conn : (shoreGraph G R).Preconnected)
    (other : (shoreGraph G (fun v => !R v)).Preconnected)
    (black : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false) :
    rimSectorCount G R 1 + rimSectorCount G R 3 + rimSectorCount G R 5 = 9 ∧
      rimSectorCount G R 3 + 2 * rimSectorCount G R 5 = 6 + squaresInside G R ∧
      rimSectorCount G R 1 + squaresInside G R = 3 + rimSectorCount G R 5 := by
  classical
  have count := mixed_eq_boundary R ins out conn other
  let T := mixedFaces G R
  have choices (f : Face G) (hf : f ∈ T) :=
    monochrome_rim_sector P count black hf
  have byCard : T.card = ∑ f ∈ T,
      ((if sectors R f = 1 then 1 else 0) + (if sectors R f = 3 then 1 else 0) +
        (if sectors R f = 5 then 1 else 0) : ℕ) := by
    calc
      T.card = ∑ _f ∈ T, (1 : ℕ) := by simp
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro f hf
    rcases choices f hf with h|h|h <;> simp [h]
  have bySector : (∑ f ∈ T, sectors R f) = ∑ f ∈ T,
      ((if sectors R f = 1 then 1 else 0) + 3 * (if sectors R f = 3 then 1 else 0) +
        5 * (if sectors R f = 5 then 1 else 0) : ℕ) := by
    apply Finset.sum_congr rfl
    intro f hf
    rcases choices f hf with h|h|h <;> simp [h]
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_boole] at byCard bySector
  change T.card = rimSectorCount G R 1 + rimSectorCount G R 3 + rimSectorCount G R 5 at byCard
  change (∑ f ∈ T, sectors R f) =
    rimSectorCount G R 1 + 3 * rimSectorCount G R 3 + 5 * rimSectorCount G R 5 at bySector
  have curve := rim_curvature R ins out conn other count
  change T.card = _ at count
  change (∑ f ∈ T, sectors R f) + 6 = _ at curve
  omega

open Site Fold in
/-- A mixed face whose outside interval consists of one vertex contains
a strict low ear. The ear has one low neighbor, determining which
incident face can have that outside interval. -/
theorem old_singleton_outside_ear (P : Bipartition G) (r : Face G)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    {f : Face G} (single : sectors (fun v => !highShore P r s h v) f = 1) :
    ∃ w ∈ lowWhites P r s h, w ∈ f.val ∧
      ∀ g : Face G, sectors (fun v => !highShore P r s h v) g = 1 →
        w ∈ g.val → g = f := by
  classical
  let R := highShore P r s h
  obtain ⟨w,hw⟩ := one_inside_endpoint single
  obtain ⟨wf,wo⟩ := (hw w).mpr rfl
  have wOut : R w = false := by simpa [R] using wo
  obtain ⟨L⟩ := Branch600.link_exists (G := G) w
  obtain ⟨i,fi⟩ := L.corners f wf
  have high {j : Fin 3} (ij : i ≠ j) : R (L.nbr j) = true := by
    have touch := (L.touches i j).mpr ij
    have mf : L.nbr j ∈ f.val := fi ▸ (touch_ends touch).2
    cases e : R (L.nbr j)
    · have inComp : (!R (L.nbr j)) = true := by rw [e]; rfl
      have eq := (hw _).mp ⟨mf,inComp⟩
      have loop := L.adjacent j
      rw [eq] at loop
      exact False.elim ((G.simple w).2 loop)
    · rfl
  have other_index (a b : Fin 3) : ∃ j : Fin 3, a ≠ j ∧ b ≠ j := by
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨j,hij,_⟩ := other_index i i
  have gate := Branch411.old_high_gate P r cut
    (G.symmetric _ _ (L.adjacent j)) (high hij) wOut
  have pure : Strict s (!s r) w := by
    intro q wq
    obtain ⟨k,qk⟩ := L.corners q wq
    obtain ⟨l,il,kl⟩ := other_index i k
    exact (of_decide_eq_true (high il)).2 q (qk ▸ (touch_ends ((L.touches k l).mpr kl)).2)
  have ear : w ∈ lowWhites P r s h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,gate.2.1,gate.2.2.2,pure⟩
  obtain ⟨a,b,fan,ah,bw,_⟩ := strict_white_has_fan P r cut gate.2.1 gate.2.2.2 pure
  have bh : level P r b = h := by
    have hr := height_of_radius P r fan.2.1
    have hi := fan_black_high P r fan b fan.2.1 fan.1
    simp [phase,fan.1] at hr
    unfold level
    omega
  have bOut : R b = false := by simp [R,highShore,highPart,bh]
  obtain ⟨l,lb⟩ := L.neighbors b (G.symmetric _ _ bw)
  have omitted {g : Face G} {k : Fin 3} (qk : L.face k = g)
      (gs : sectors (fun v => !R v) g = 1) (wg : w ∈ g.val) : k = l := by
    apply Classical.byContradiction
    intro kl
    obtain ⟨u,only⟩ := one_inside_endpoint gs
    have wu : w = u := (only w).mp ⟨wg,by simp [wOut]⟩
    have on : b ∈ g.val := qk ▸ (lb ▸ (touch_ends ((L.touches k l).mpr kl)).2)
    have bu : b = u := (only b).mp ⟨on,by simp [bOut]⟩
    exact (G.simple b).2 ((wu.trans bu.symm) ▸ bw)
  refine ⟨w,ear,wf,fun g gs wg => ?_⟩
  obtain ⟨k,qk⟩ := L.corners g wg
  exact qk.symm.trans ((congrArg L.face ((omitted qk gs wg).trans
    (omitted fi single wf).symm)).trans fi)

open Site Fold in
/-- Every five-sector face of an old integer shore consumes a different
strict low ear. This applies without connectedness or an arity bound. -/
theorem old_five_sector_le_ears (P : Bipartition G) (r : Face G)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h) :
    rimSectorCount G (highShore P r s h) 5 ≤ (lowWhites P r s h).card := by
  classical
  let R := highShore P r s h
  let T := (mixedFaces G R).filter (fun f => sectors R f = 5)
  have single (f : ↥T) : sectors (fun v => !R v) f.val = 1 := by
    have sector := (Finset.mem_filter.mp f.property).2
    have total := reverse_sectors R f.val
    have length := (G.facial _ (List.mem_toFinset.mp f.val.property)).2
    omega
  have ear (f : ↥T) := old_singleton_outside_ear P r cut (single f)
  let pick (f : ↥T) : ↥(lowWhites P r s h) := ⟨(ear f).choose,(ear f).choose_spec.1⟩
  have injective : Function.Injective pick := by
    intro f g eq
    have same : (ear f).choose = (ear g).choose := congrArg Subtype.val eq
    exact Subtype.ext ((ear f).choose_spec.2.2 g.val (single g)
      (same.symm ▸ (ear g).choose_spec.2.1)).symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick injective

open Site Fold in
/-- An old monochromatic nine-edge bond with at most two strict ears
has at most five total single-sector faces and internal square faces. -/
theorem old_nine_rim_sector_bound (P : Bipartition G) (r : Face G)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    (two : (lowWhites P r s h).card ≤ 2) :
    let R := highShore P r s h
    boundaryLength (G := G) R = 9 →
    (∃ v, R v = true) → (∃ v, R v = false) →
    (shoreGraph G R).Preconnected →
    (shoreGraph G (fun v => !R v)).Preconnected →
    rimSectorCount G R 1 + squaresInside G R ≤ 5 := by
  dsimp only
  intro nine ins out conn other
  have black (d : Dart G) (hd : d ∈ crossings (G := G) (highShore P r s h)) :=
    (Branch411.old_high_gate P r cut (adjacent G d)
      (mem_crossings.mp hd).1 (mem_crossings.mp hd).2).1
  have profile := monochrome_nine_curvature P nine ins out conn other black
  have five := old_five_sector_le_ears P r cut
  omega

/-- When the mixed faces admit unique crossings, an inside vertex
whose two face-neighbors lie outside is the entire inside interval. -/
theorem singleton_sector_of_face_neighbors {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    {f : Face G} {w : Fin n} (wf : w ∈ f.val) (win : R w = true)
    (outside : ∀ v, Touch f.val w v → R v = false) : sectors R f = 1 := by
  have fst : (darts f.val).map Prod.fst = f.val := by
    rw [darts]
    apply List.map_fst_zip
    dsimp only [List.rotateLeft]
    split <;> simp
    omega
  obtain ⟨⟨a,y⟩,edge,h⟩ := List.mem_map.mp (fst.symm ▸ wf)
  change a = w at h
  subst a
  have yout := outside y (.inl edge)
  obtain ⟨os,is,verts,ds,lo,hi⟩ := arcs_of_exit count edge win yout
  have nil : is = [] := by
    have ends : ∀ l : List (Fin n), l = [] ∨ ∃ pre v, l = pre ++ [v] := by
      intro l
      induction l with
      | nil => exact Or.inl rfl
      | cons a rest ih =>
        rcases ih with rfl|⟨pre,v,h⟩
        · exact Or.inr ⟨[],a,rfl⟩
        · exact Or.inr ⟨a::pre,v,by rw [h]; rfl⟩
    rcases ends is with nil|⟨pre,v,tail⟩
    · exact nil
    have vin := hi v (by simp [tail])
    let start := (w :: y :: os) ++ pre
    have rot : (start ++ [v]).rotate start.length = v :: start := by
      rw [List.rotate_append_length_eq]
      rfl
    have ds' : (darts (v :: start)).Perm (darts f.val) := by
      rw [←rot,rotate_darts]
      exact (List.rotate_perm _ _).trans (by simpa only [start,List.append_assoc,tail] using ds)
    have hit : (v,w) ∈ darts (v :: start) := by
      exact zip_prefix_darts v [w] ((y::os) ++ pre) (by simp)
    simp [outside v (.inr (ds'.mem_iff.mp hit))] at vin
  simpa [nil] using sectors_of_arcs verts win yout lo hi

open Site Fold in
/-- Every strict low ear has one opposite face with a singleton
outside interval. Its color is the color of the square root. -/
theorem old_ear_singleton_tip (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    (count : (mixedFaces G (highShore P r s h)).card =
      boundaryLength (G := G) (highShore P r s h))
    {w z : Fin n} (wm : w ∈ lowWhites P r s h) (zm : z ∈ lowWhites P r s h)
    (wz : w ≠ z) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    ∃ q ∈ mixedFaces G (highShore P r s h), w ∈ q.val ∧ c q = c r ∧
      sectors (fun v => !highShore P r s h v) q = 1 := by
  classical
  let R := highShore P r s h
  let Q (v : Fin n) := !R v
  obtain ⟨p,q,b,fan,arrival,ht,_,qs⟩ := Branch222.old_ear_arrival P r sq cut wm zm wz
  have wl := (Finset.mem_filter.mp wm).2.2.1
  have wOut : R w = false := by simp [R,highShore,highPart,wl]
  have hi (v : Fin n) (t : Touch q.val w v) : R v = true := by
    have rise := arrival.unitRise
    have lv := (Branch411.arrival_levels P r fan arrival).2.2.2 v
      (touch_adj (List.mem_toFinset.mp q.property) t) (fun eq =>
        arrival.leftNew (eq ▸ (touch_ends t).2))
    have gt : h < level P r v := by omega
    exact decide_eq_true ⟨gt,qs ▸ strict_off_level cut gt.ne' (touch_ends t).2⟩
  obtain ⟨v,_,_,wv,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) arrival.wedge.1
  have reversed : (mixedFaces G Q).card = boundaryLength (G := G) Q := by
    change (mixedFaces G (fun v => !R v)).card = boundaryLength (fun v => !R v)
    rw [reverse_mixed,reverse_boundary]
    exact count
  have one := singleton_sector_of_face_neighbors reversed arrival.wedge.1
    (show Q w = true by simp [Q,wOut]) (fun v t => by simp [Q,hi v t])
  exact ⟨q,cross_has_mixed (hi v wv) wOut (touch_ends wv).2 arrival.wedge.1,
    arrival.wedge.1,Branch411.arrival_color P r c proper fan arrival,one⟩

open Site Fold in
/-- The mixed faces with one outside sector are in bijection with the
strict low ears once the old square-rooted level has two ears. -/
theorem old_two_ears_singleton_count (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    (count : (mixedFaces G (highShore P r s h)).card =
      boundaryLength (G := G) (highShore P r s h))
    (two : 2 ≤ (lowWhites P r s h).card) :
    let R := highShore P r s h
    rimSectorCount G (fun v => !R v) 1 = (lowWhites P r s h).card := by
  classical
  let R := highShore P r s h
  let Q (v : Fin n) := !R v
  let T := (mixedFaces G Q).filter (fun f => sectors Q f = 1)
  let E := lowWhites P r s h
  change T.card = E.card
  have single (q : ↥T) : sectors Q q.val = 1 := (Finset.mem_filter.mp q.property).2
  have hasEar (q : ↥T) := old_singleton_outside_ear P r cut (single q)
  let toEar (q : ↥T) : ↥E := ⟨(hasEar q).choose,(hasEar q).choose_spec.1⟩
  have inj : Function.Injective toEar := by
    intro q q' eq
    have h : (hasEar q).choose = (hasEar q').choose := congrArg Subtype.val eq
    exact Subtype.ext ((hasEar q).choose_spec.2.2 q'.val (single q')
      (h.symm ▸ (hasEar q').choose_spec.2.1)).symm
  have sur : Function.Surjective toEar := by
    intro w
    have bound : 2 ≤ E.card := two
    obtain ⟨u,ue,v,ve,uv⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
    have other : ∃ z ∈ E, w.val ≠ z := by
      by_cases h : w.val = u
      · exact ⟨v,ve,fun hv => uv (h.symm.trans hv)⟩
      · exact ⟨u,ue,h⟩
    obtain ⟨z,zm,wz⟩ := other
    obtain ⟨c,proper⟩ := face_three_color G
    obtain ⟨q,qm,wq,_,one⟩ := old_ear_singleton_tip P r sq cut count w.property zm wz c proper
    have mix : q ∈ mixedFaces G Q := (reverse_mixed R).symm ▸ qm
    let t : ↥T := ⟨q,Finset.mem_filter.mpr ⟨mix,one⟩⟩
    obtain ⟨x,xSpec⟩ := one_inside_endpoint one
    have inside {u : Fin n} (he : u ∈ E) : Q u = true := by
      have eq := (Finset.mem_filter.mp he).2.2.1
      simp [Q,R,highShore,highPart,eq]
    have wx := (xSpec w.val).mp ⟨wq,inside w.property⟩
    have ex := (xSpec (toEar t).val).mp ⟨(hasEar t).choose_spec.2.1,inside (toEar t).property⟩
    exact ⟨t,Subtype.ext (ex.trans wx.symm)⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective toEar ⟨inj,sur⟩)

open Site Fold in
/-- Curvature on the low side of an old two-ear nine-edge bond. If
only the root square lies wholly outside, every face meeting the high
shore in one vertex is a square. -/
theorem old_two_ears_nine_outer_curvature (P : Bipartition G) (r : Face G)
    (sq : r.val.length = 4)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    (two : (lowWhites P r s h).card = 2) :
    let R := highShore P r s h
    let Q : Fin n → Bool := fun v => !R v
    boundaryLength (G := G) R = 9 →
    (∃ v, R v = true) → (∃ v, R v = false) →
    (shoreGraph G R).Preconnected →
    (shoreGraph G Q).Preconnected →
    squaresInside G Q = 1 + rimSectorCount G Q 5 := by
  dsimp only
  intro nine ins out conn other
  let R := highShore P r s h
  let Q (v : Fin n) := !R v
  let opposite : Bipartition G :=
    ⟨fun v => !P.part v,fun u v uv => by simp [P.cross u v uv]⟩
  have count := mixed_eq_boundary R ins out conn other
  have exactTwo := (old_two_ears_singleton_count P r sq cut count two.ge).trans two
  have gates (d : Dart G) (hd : d ∈ crossings (G := G) Q) :
      opposite.part d.val.1 = false := by
    obtain ⟨u,v⟩ := mem_crossings.mp hd
    have u' : R d.val.1 = false := by simpa [Q] using u
    have v' : R d.val.2 = true := by simpa [Q] using v
    have color := (Branch411.old_high_gate P r cut
      (G.symmetric _ _ (adjacent G d)) v' u').2.1
    simp [opposite,color]
  have nineQ : boundaryLength (G := G) Q = 9 := (reverse_boundary R).trans nine
  have complement : (fun v => !Q v) = R := by
    funext v
    simp [Q]
  have transfer (U V : Fin n → Bool) (eq : U = V)
      (hV : (shoreGraph G V).Preconnected) : (shoreGraph G U).Preconnected := by
    subst V
    exact hV
  have oppConn := transfer _ _ complement conn
  have profile := monochrome_nine_curvature opposite nineQ (by simpa [Q] using out)
    (by simpa [Q] using ins) other oppConn gates
  change squaresInside G Q = 1 + rimSectorCount G Q 5
  change rimSectorCount G Q 1 = 2 at exactTwo
  omega

#print axioms monochrome_rim_sector
#print axioms monochrome_nine_curvature
#print axioms old_singleton_outside_ear
#print axioms old_five_sector_le_ears
#print axioms old_nine_rim_sector_bound
#print axioms singleton_sector_of_face_neighbors
#print axioms old_ear_singleton_tip
#print axioms old_two_ears_singleton_count
#print axioms old_two_ears_nine_outer_curvature

end HeZhang.FacialMap.Sphere.Disk
