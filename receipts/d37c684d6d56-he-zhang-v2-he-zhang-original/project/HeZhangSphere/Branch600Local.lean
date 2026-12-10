import HeZhangSphere.Branch600Pairing
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

def visited (q : Face G) (u : Fin n) (p g : Face G) := g = p ∨ ∃ b, Track P r q u g b

private theorem external_side {q : Face G} {b w} (bq : b ∈ q.val) (bw : w ∈ G.neighbors b)
    (wq : w ∉ q.val) {e : Edge G} (be : atVertex b e) (we : ¬atVertex w e) : q ∈ sides e := by
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,qi⟩ := S.corners _ bq
  obtain ⟨j,wj⟩ := S.neighbors _ bw
  have ij : i = j := by
    by_contra ne
    exact wq (qi ▸ wj ▸ (touch_ends ((S.touches i j).mpr ne)).2)
  subst j
  have touch {x} (adj : x ∈ G.neighbors b) (xw : x ≠ w) : Touch q.val b x := by
    obtain ⟨j,hj⟩ := S.neighbors _ adj
    exact qi ▸ hj ▸ (S.touches i j).mpr (fun e => xw ((hj.symm.trans (congrArg S.nbr e.symm)).trans wj))
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have h : Touch q.val (src G e) (dst G e) := by
    rcases be with be|be
    · exact be ▸ touch (be ▸ adj) (fun h => we (Or.inr h))
    · exact be ▸ (touch (be ▸ G.symmetric _ _ adj) (fun h => we (Or.inl h))).symm
  rcases h with d|d
  · exact Finset.mem_insert.mpr (Or.inl ((faceOf_eq G (d := e.val)).mpr d).symm)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((faceOf_eq G (d := reverseDart G e.val)).mpr d).symm))

theorem Inward.changed_side {q p b w} (a : Inward P r q p b w) (f : Fin n → ℚ) {e : Edge G}
    (change : load P (inwardPotential f b w) e ≠ load P f e) : q ∈ sides e ∨ p ∈ sides e := by
  have B := ((a.tips P r q).1.mpr rfl)
  have W := ((a.tips P r p).2.mpr rfl)
  by_cases be : atVertex b e <;> by_cases we : atVertex w e
  · simp [inward_load P f a.start.black a.white,be,we] at change
  · exact Or.inl (external_side B.1 a.across B.2 be we)
  · exact Or.inr (external_side W.1 (G.symmetric _ _ a.across) W.2 we be)
  · simp [inward_load P f a.start.black a.white,be,we] at change

/-- A repaired suffix, including where an edge change or a centroid
change can occur. Both qualifiers refer to real faces. -/
structure Push (owner : Face G → Prop) (q p : Face G) (f : Fin n → ℚ) : Prop where
  binary : Binary P f
  size : (supp P f).card = (supp P (initial P r)).card
  low : ∀ x, level P r x < height P r (corner q)/6 → f x = initial P r x
  occ : ∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = q then 1 else 0)
  edge : ∀ e, load P f e ≠ load P (initial P r) e → ∃ g ∈ sides e, owner g
  shift : ∀ x, f x ≠ initial P r x → f x = initial P r x - 1 ∧ ∃ g, x ∈ g.val ∧ owner g

theorem initial_binary : Binary P (initial P r) := by
  intro e
  unfold initial
  rw [height_load]
  split <;> simp

private theorem emptyPush (owner : Face G → Prop) (p : Face G) : Push P r owner p p (initial P r) := by
  refine ⟨initial_binary P r,rfl,fun _ _ => rfl,?_,fun _ h => False.elim (h rfl),fun _ h => False.elim (h rfl)⟩
  intro g; rw [initial_occ]; ring

private theorem Push.prepend {owner q u p b w f} (tail : Push P r owner u p f)
    (a : Inward P r q u b w) (oq : owner q) (ou : owner u) :
    Push P r owner q p (inwardPotential f b w) := by
  obtain ⟨bin,sz⟩ := a.splice P r f tail.binary tail.low
  have band := a.band P r
  have neq : b ≠ w := unequal G (dartOf G a.across)
  refine ⟨bin,sz.trans tail.size,?_,?_,?_,?_⟩
  · intro x hx
    have xb : x ≠ b := by rintro rfl; omega
    have xw : x ≠ w := by rintro rfl; omega
    simp [inwardPotential,xb,xw,tail.low x (by omega)]
  · intro g; rw [a.transfers P r,tail.occ]; ring
  · intro e ne
    by_cases changed : load P (inwardPotential f b w) e = load P f e
    · exact tail.edge e (fun eq => ne (changed.trans eq))
    rcases a.changed_side P r f changed with h|h
    · exact ⟨_,h,oq⟩
    · exact ⟨_,h,ou⟩
  · intro x ne
    by_cases xb : x = b
    · subst x
      exact ⟨by simp [inwardPotential,neq,tail.low b (by omega)],q,a.start.onFace,oq⟩
    by_cases xw : x = w
    · subst x
      exact ⟨by simp [inwardPotential,neq.symm,tail.low w (by omega)],u,a.target,ou⟩
    simpa [inwardPotential,xb,xw] using tail.shift x (by simpa [inwardPotential,xb,xw] using ne)

def Recorded (s : Face G) (u : Fin n) (f : Fin n → ℚ) := ∀ x, f x ≠ initial P r x →
  ∃ q p b w, Track P r s u q b ∧ Inward P r q p b w ∧ (x = b ∨ x = w) ∧
    f b = initial P r b - 1 ∧ f w = initial P r w - 1

private theorem record_prepend {s u q p b w f} (tr : Track P r s u q b)
    (a : Inward P r q p b w) (tail : Recorded P r s u f)
    (low : ∀ x, level P r x < height P r (corner p)/6 → f x = initial P r x) :
    Recorded P r s u (inwardPotential f b w) := by
  intro x ne
  have band := a.band P r
  have bw : b ≠ w := unequal G (dartOf G a.across)
  have oldB := low b (by omega)
  have oldW := low w (by omega)
  have curr (h : x = b ∨ x = w) := And.intro h (And.intro
    (show inwardPotential f b w b = initial P r b-1 by simp [inwardPotential,bw,oldB])
    (show inwardPotential f b w w = initial P r w-1 by simp [inwardPotential,bw.symm,oldW]))
  by_cases hit : x = b ∨ x = w
  · exact ⟨q,p,b,w,tr,a,curr hit⟩
  push_neg at hit
  obtain ⟨Q,T,B,W,path,step,ends,fb,fw⟩ := tail x (by simpa [inwardPotential,hit.1,hit.2] using ne)
  have kept {z} (m : f z = initial P r z - 1) : inwardPotential f b w z = f z := by
    have zb : z ≠ b := by rintro rfl; linarith
    have zw : z ≠ w := by rintro rfl; linarith
    simp [inwardPotential,zb,zw]
  exact ⟨Q,T,B,W,path,step,ends,(kept fb).trans fb,(kept fw).trans fw⟩

theorem Lands.localized_record {q b p w} (land : Lands P r q b (.integer p w)) :
    ∃ f, Push P r (visited P r q b p) q p f ∧ Recorded P r q b f := by
  cases land with
  | @integer t x _ _ start last peak =>
    let O := visited P r q b p
    have first : Push P r O t p (inwardPotential (initial P r) x w) :=
      (emptyPush P r O p).prepend P r last (Or.inr ⟨x,start⟩) (Or.inl rfl)
    have firstHist : Recorded P r q b (inwardPotential (initial P r) x w) :=
      record_prepend P r start last (fun _ n => False.elim (n rfl)) (fun _ _ => rfl)
    have before {t x} (st : Track P r q b t x) {f} (tail : Push P r O t p f) (hist : Recorded P r q b f) :
        ∃ g, Push P r O q p g ∧ Recorded P r q b g := by
      induction st generalizing f with
      | start => exact ⟨_,tail,hist⟩
      | @step t u x v z prev a wh ih =>
        exact ih (tail.prepend P r a (Or.inr ⟨x,prev⟩) (Or.inr ⟨z,prev.step a wh⟩))
          (record_prepend P r prev a hist tail.low)
    exact before start first firstHist

theorem Lands.localized {q b p w} (land : Lands P r q b (.integer p w)) :
    ∃ f, Push P r (visited P r q b p) q p f := by
  obtain ⟨f,z,_⟩ := land.localized_record P r
  exact ⟨f,z⟩

theorem Track.high_unique {q b t v q' b' y} (tr : Track P r q b t v) (tr' : Track P r q' b' t y) :
    q = q' := by
  cases tr with
  | start s h =>
    cases tr' with
    | start => rfl
    | step _ a _ => have := a.regular_target P r; omega
  | @step prevFace endFace oldBlack oldWhite nextBlack old a h =>
    cases tr' with
    | start s _ => have := a.regular_target P r; omega
    | step old' a' h' =>
      have pm := List.mem_toFinset.mp t.property
      obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors pm a.target
      have notLow {x} (touch : Touch t.val oldWhite x) {z} (wh : HighWedge P r t z) : x ≠ z := by
        rintro rfl; exact Nat.lt_asymm wh.high (a.flankLow _ touch)
      have vy : v = y := by
        by_contra ne
        have nd : [i,j,v,y].Nodup := by
          simp [ij,ne,notLow ti h,notLow ti h',notLow tj h,notLow tj h']
        have mem {x} (touch : Touch t.val oldWhite x) : x ∈ t.val.filter (fun z => !P.part z) := by
          simp [(touch_ends touch).2,P.cross _ _ (touch_adj pm touch),a.white]
        have cap := packing_length _ (t.val.filter (fun z => !P.part z)) nd (by
          simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro (mem ti) ⟨mem tj,by simp [h.onFace,h.black],by simp [h'.onFace,h'.black]⟩)
        have white := face_whites P t
        have s := (List.filter_append_perm P.part t.val).length_eq
        have len := (G.facial _ pm).2
        simp only [List.length_cons,List.length_nil] at cap
        simp only [List.length_append] at s
        omega
      cases vy
      exact ((old.step a h).unique_origin P r (old'.step a' h')).1

end HeZhang.FacialMap.Sphere.Branch600
