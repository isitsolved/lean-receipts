import HeZhangSphere.RimMatching

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem two_sectors_of_disjoint_gates {R : Fin n → Bool} {p : Face G} {e d : Edge G}
    (eg : e ∈ gateEdges G R) (dg : d ∈ gateEdges G R) (ep : p ∈ sides e) (dp : p ∈ sides d)
    (separate : ∀ u : Fin n, atVertex u e → ¬atVertex u d) : 2 ≤ sectors R p := by
  obtain ⟨x,xe,rx,_⟩ := inner_endpoint eg
  obtain ⟨y,yd,ry,_⟩ := inner_endpoint dg
  have ne : x ≠ y := fun h => separate x xe (h ▸ yd)
  have sub : ({x,y} : Finset (Fin n)) ⊆ p.val.toFinset.filter (fun v => R v) := by
    intro u hu
    rcases (show u = x ∨ u = y by simpa using hu) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (end_on_side xe ep),rx⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (end_on_side yd dp),ry⟩
  simpa [ne,sectors] using Finset.card_le_card sub

theorem two_to_four_sectors {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (sep : ∀ e ∈ gateEdges G R, ∀ d ∈ gateEdges G R, ∀ x : Fin n, atVertex x e → atVertex x d → e = d)
    {p : Face G} (mix : p ∈ mixedFaces G R) : 2 ≤ sectors R p ∧ sectors R p ≤ 4 := by
  classical
  obtain ⟨e,d,ne,gates⟩ := two_gates_at_face count mix
  have ep : e ∈ (gateEdges G R).filter (fun z => p ∈ sides z) := by simp [gates]
  have dp : d ∈ (gateEdges G R).filter (fun z => p ∈ sides z) := by simp [gates]
  have h := Finset.mem_filter.mp ep
  have j := Finset.mem_filter.mp dp
  have no (x) (xe : atVertex x e) (xd : atVertex x d) : False := ne (sep e h.1 d j.1 x xe xd)
  have low := two_sectors_of_disjoint_gates h.1 j.1 h.2 j.2 (fun x hx hd => no x hx hd)
  have flip {e : Edge G} (eg : e ∈ gateEdges G R) : e ∈ gateEdges G (fun v => !R v) :=
    (gateEdges_iff e).2 (fun eq => (gateEdges_iff e).1 eg (by simpa using congrArg Bool.not eq))
  have high := two_sectors_of_disjoint_gates (flip h.1) (flip j.1) h.2 j.2 (fun x hx hd => no x hx hd)
  have hsum := reverse_sectors R p
  have len := (G.facial _ (List.mem_toFinset.mp p.property)).2
  exact ⟨low,by omega⟩

private theorem colors_disjoint (part : (A ++ B ++ C).Perm G.faces) :
    (∀ f ∈ A, f ∉ B) ∧ (∀ f ∈ A, f ∉ C) ∧ (∀ f ∈ B, f ∉ C) := by
  have p := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  exact ⟨fun f fa fb => (List.pairwise_append.mp p.1).2.2 _ fa _ fb rfl,
    fun f fa fc => p.2.2 _ (List.mem_append_left B fa) _ fc rfl,
    fun f fb fc => p.2.2 _ (List.mem_append_right A fb) _ fc rfl⟩

/-- For a chordless rim with color sequence A–B–A–C, each A face has
three inside sectors. The remaining two faces have two or four. -/
theorem three_color_sectors {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h}) (MF : mixedFaces G R = {a,b,c,d})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d}) (hs : sides h = {d,a})
    (noAC : ¬Adjacent a c) (noBD : ¬Adjacent b d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ha : a.val ∈ A) (hb : b.val ∈ B) (hc : c.val ∈ A) (hd : d.val ∈ C) :
    sectors R a = 3 ∧ sectors R c = 3 ∧
      (sectors R b = 2 ∨ sectors R b = 4) ∧ (sectors R d = 2 ∨ sectors R d = 4) := by
  classical
  have count := (curvature_of_four R four).1.trans four.symm
  have sep := gate_matching_of_no_diagonal distinct EG es fs gs hs noAC noBD
  have bound (p : Face G) (hp : p ∈ mixedFaces G R) := two_to_four_sectors count sep hp
  have ⟨ab,ac',bc'⟩ := colors_disjoint part
  have disjoint {p q : Face G} (xp : p.val ∈ A) (xq : q.val ∈ B) : p ≠ q :=
    fun e => ab _ xp (e.symm ▸ xq)
  have ad : a ≠ d := fun e => ac' _ ha (e.symm ▸ hd)
  have cd : c ≠ d := fun e => ac' _ hc (e.symm ▸ hd)
  have bd : b ≠ d := fun e => bc' _ hb (e.symm ▸ hd)
  have an : a ≠ c := fun e => (List.nodup_cons.mp distinct).1 (by simp [e])
  obtain ⟨M,uses,alt⟩ := color_pair_matching part ac bc cc
  have me : matchingEdge M e := (matching_color_edges part cc uses e).2 ⟨a,ha,b,hb,es⟩
  have mf : matchingEdge M f := (matching_color_edges part cc uses f).2
    ⟨c,hc,b,hb,fs.trans (Finset.pair_comm ..)⟩
  have badAB {k : Edge G} (hit : d ∈ sides k) : ¬matchingEdge M k := by
    intro m
    obtain ⟨p,pa,q,qb,s⟩ := (matching_color_edges part cc uses k).1 m
    rcases (show d = p ∨ d = q by simpa [s] using hit) with eq|eq
    · exact ac' _ pa (eq ▸ hd)
    · exact bc' _ qb (eq ▸ hd)
  have ng := badAB (k := g) (by simp [gs])
  have nh := badAB (k := h) (by simp [hs])
  have af : (gateEdges G R).filter (fun k => a ∈ sides k ∧ matchingEdge M k) = {e} := by
    ext k
    constructor
    · intro hk
      obtain ⟨kg,kf,km⟩ := Finset.mem_filter.mp hk
      rcases (show k = e ∨ k = f ∨ k = g ∨ k = h by simpa [EG] using kg) with rfl|rfl|rfl|rfl
      · exact Finset.mem_singleton_self _
      · simp [fs,disjoint ha hb,an] at kf
      · exact False.elim (ng km)
      · exact False.elim (nh km)
    · intro hk
      obtain rfl := Finset.mem_singleton.mp hk
      exact Finset.mem_filter.mpr ⟨by simp [EG],by simp [es],me⟩
  have cf : (gateEdges G R).filter (fun k => c ∈ sides k ∧ matchingEdge M k) = {f} := by
    ext k
    constructor
    · intro hk
      obtain ⟨kg,kf,km⟩ := Finset.mem_filter.mp hk
      rcases (show k = e ∨ k = f ∨ k = g ∨ k = h by simpa [EG] using kg) with rfl|rfl|rfl|rfl
      · simp [es,an.symm,disjoint hc hb] at kf
      · exact Finset.mem_singleton_self _
      · exact False.elim (ng km)
      · exact False.elim (nh km)
    · intro hk
      obtain rfl := Finset.mem_singleton.mp hk
      exact Finset.mem_filter.mpr ⟨by simp [EG],by simp [fs],mf⟩
  obtain ⟨N,nu,na⟩ := bc_matching part ac bc cc
  have rot : (B ++ C ++ A).Perm G.faces := by
    apply List.Perm.trans _ part
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := B ++ C) (l₂ := A))
  have nmat {e : Edge G} {p : Face G} (pa : p.val ∈ A) (hp : p ∈ sides e) : ¬matchingEdge N e := by
    intro m
    obtain ⟨u,ub,v,vc,uv⟩ := (matching_color_edges rot ac nu e).1 m
    rcases (show p = u ∨ p = v by simpa [uv] using hp) with eq|eq
    · exact ab _ pa (eq.symm ▸ ub)
    · exact ac' _ pa (eq.symm ▸ vc)
  have no (k) (kg : k ∈ gateEdges G R) : ¬matchingEdge N k := by
    rcases (show k = e ∨ k = f ∨ k = g ∨ k = h by simpa [EG] using kg) with rfl|rfl|rfl|rfl
    · exact nmat ha (by simp [es])
    · exact nmat hc (by simp [fs])
    · exact nmat hc (by simp [gs])
    · exact nmat ha (by simp [hs])
  have even {p : Face G} (hp : p.val ∈ B ++ C) : Even (sectors R p) := by
    have empty : (gateEdges G R).filter (fun k => p ∈ sides k ∧ matchingEdge N k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun k hk h => no k hk h.2)
    have v := matching_border_eq N R (na _ hp)
    rw [empty,Finset.card_empty] at v
    obtain ⟨j,hj⟩ := sector_parity N R (na _ hp)
    exact ⟨j,by omega⟩
  have odd {p : Face G} (hp : p.val ∈ A) (h : (border R M p).card = 1) : ∃ k, sectors R p = 1 + 2*k := by
    simpa [h] using sector_parity M R (alt _ (List.mem_append_left B hp))
  have oa := odd ha ((matching_border_eq M R (alt _ (List.mem_append_left B ha))).trans (by simp [af]))
  have oc := odd hc ((matching_border_eq M R (alt _ (List.mem_append_left B hc))).trans (by simp [cf]))
  have eb := even (p := b) (List.mem_append_left C hb)
  have ed := even (p := d) (List.mem_append_right B hd)
  have ba := bound a (by simp [MF])
  have bb := bound b (by simp [MF])
  have bcv := bound c (by simp [MF])
  have bdd := bound d (by simp [MF])
  obtain ⟨u,hu⟩ := oa
  obtain ⟨v,hv⟩ := oc
  obtain ⟨i,hi⟩ := eb
  obtain ⟨j,hj⟩ := ed
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.three_color_sectors
