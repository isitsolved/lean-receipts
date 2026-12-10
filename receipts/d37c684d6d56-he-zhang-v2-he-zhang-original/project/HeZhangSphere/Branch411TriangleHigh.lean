import HeZhangSphere.Branch411TriangleAscent
import HeZhangSphere.Branch222IntegerSplit

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def faceHighs (q : Face G) (b : Bool) : Finset (Fin n) :=
  q.val.toFinset.filter (fun x => P.part x = b ∧ dist P o (corner q) < dist P o (center x))

theorem face_high_mem {q : Face G} {b : Bool} {x : Fin n} :
    x ∈ faceHighs P o q b ↔ x ∈ q.val ∧ P.part x = b ∧ dist P o (corner q) < dist P o (center x) := by
  classical
  simp [faceHighs]

theorem face_radial_ne {q : Face G} {x : Fin n} (xq : x ∈ q.val) :
    dist P o (center x) ≠ dist P o (corner q) := by
  have h := triangle_radius P o xq
  cases e : P.part x <;> simp [phase,e] at h <;> omega

theorem face_high_low (q : Face G) (b : Bool) :
    2*((faceHighs P o q b).card+(faceLows P o q b).card) = q.val.length := by
  classical
  let T := q.val.toFinset.filter (fun v => P.part v = b)
  have H : T.filter (fun x => dist P o (corner q) < dist P o (center x)) = faceHighs P o q b := by
    ext x
    simp [T,faceHighs,and_assoc]
  have L : T.filter (fun x => ¬dist P o (corner q) < dist P o (center x)) = faceLows P o q b := by
    ext x
    by_cases xq : x ∈ q.val
    · have ne := face_radial_ne P o xq
      have eq : (¬dist P o (corner q) < dist P o (center x)) ↔ dist P o (center x) < dist P o (corner q) := by omega
      have le : (dist P o (center x) ≤ dist P o (corner q)) ↔ dist P o (center x) < dist P o (corner q) := by omega
      simp [T,faceLows,xq,le,and_assoc]
    · simp [T,faceLows,xq]
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s := T)
    (fun x => dist P o (corner q) < dist P o (center x))
  rw [H,L] at total
  rw [total]
  have whites := Fold.face_whites P q
  have together := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at together
  have eq : T = (q.val.filter (fun x => P.part x == b)).toFinset := by ext; simp [T]
  rw [eq,List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)]
  cases b
  · have er : (fun x => P.part x == false) = (fun x => !P.part x) := by funext x; cases hx : P.part x <;> simp [hx]
    rw [er]
    omega
  · have er : (fun x => P.part x == true) = P.part := by funext x; cases hx : P.part x <;> simp [hx]
    rw [er]
    exact whites

private theorem high_wedge_of_no_white {q : Face G} {u : Fin n} (high : u ∈ faceHighs P o q false)
    (none : faceHighs P o q true = ∅) : FaceHighWedge P o q u := by
  obtain ⟨uq,black,hi⟩ := (face_high_mem P o).mp high
  refine ⟨black,uq,hi,?_⟩
  intro w uw
  have wh : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) uw),black]
  have wq := (Fold.touch_ends uw).2
  have ne := face_radial_ne P o wq
  have notHigh : ¬ dist P o (corner q) < dist P o (center w) := fun h => by
    have mem := (face_high_mem P o).mpr ⟨wq,wh,h⟩
    simp [none] at mem
  omega

theorem FaceInward.continues {q p b w} (a : FaceInward P o q p b w) (rootWhite : P.part o = true) :
    flatFace P o p ∨ ∃ u, FaceHighWedge P o p u := by
  classical
  by_cases flat : flatFace P o p
  · exact Or.inl flat
  have pr : o ∉ p.val := fun mem => by
    have h := at_corner P o mem
    have up := a.rise
    omega
  have pm := List.mem_toFinset.mp p.property
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors pm a.target
  have bx : P.part x = false := by simp [P.cross _ _ (touch_adj pm tx),a.white]
  have by' : P.part y = false := by simp [P.cross _ _ (touch_adj pm ty),a.white]
  have xm := (face_low_mem P o).mpr ⟨(Fold.touch_ends tx).2,bx,a.flankLow x tx⟩
  have ym := (face_low_mem P o).mpr ⟨(Fold.touch_ends ty).2,by',a.flankLow y ty⟩
  have atLeast : 1 < (faceLows P o p false).card := Finset.one_lt_card.mpr ⟨x,xm,y,ym,xy⟩
  have dp := face_degree_low_difference P o rootWhite p
  simp only [if_neg pr,add_zero] at dp
  have nonzero : faceDegree P o p ≠ 0 := fun z => flat ((degree_zero_iff P o rootWhite p).mp z)
  have wh := face_high_low P o p true
  have bl := face_high_low P o p false
  have len := (G.facial _ pm).2
  have none : faceHighs P o p true = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨u,uh⟩ := Finset.card_pos.mp (show 0 < (faceHighs P o p false).card by omega)
  exact Or.inr ⟨u,high_wedge_of_no_white P o uh none⟩

theorem face_saddle_high_pair (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (saddle : 2 < faceDegree P o q) :
    ∃ u v, u ≠ v ∧ FaceHighWedge P o q u ∧ FaceHighWedge P o q v := by
  classical
  obtain ⟨len,lb,_,_⟩ := face_saddle_geometry P o white oi oj ij si sj saddle
  have no : o ∉ q.val := fun oq => by rw [root_corner_degree P o white oq] at saddle; omega
  have dp := face_degree_low_difference P o white q
  simp only [if_neg no,add_zero] at dp
  have wh := face_high_low P o q true
  have bl := face_high_low P o q false
  have lo := Finset.card_pos.mpr lb
  have none : faceHighs P o q true = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp (show 1 < (faceHighs P o q false).card by omega)
  exact ⟨u,v,uv,high_wedge_of_no_white P o um none,high_wedge_of_no_white P o vm none⟩

inductive FaceStrand : Face G → Face G → Prop where
  | peak {q} : flatFace P o q → FaceStrand q q
  | extend {q p t b w} : FaceInward P o q p b w → FaceStrand p t → FaceStrand q t

theorem FaceStrand.endpoint {q p} (s : FaceStrand P o q p) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) : flatFace P o p ∧ c q = c p := by
  induction s with
  | peak h => exact ⟨h,rfl⟩
  | extend a _ ih => exact ⟨ih.1,(a.same_color P o c proper).trans ih.2⟩

theorem face_wedge_strand {q b} (wedge : FaceHighWedge P o q b)
    (rootWhite : P.part o = true) (high : 0 < dist P o (corner q)) (onlyRoot : ∀ v, FaceCenterPeak P o v → v = o) :
    ∃ p, FaceStrand P o q p ∧ Via (fun z => dist P o (corner q) < dist P o z) (center b) (corner p) := by
  classical
  let H := Finset.univ.sup (fun p : Face G => dist P o (corner p))
  have bounded (p : Face G) : dist P o (corner p) ≤ H := Finset.le_sup (f := fun p : Face G => dist P o (corner p)) (Finset.mem_univ p)
  have oz : dist P o (center o) = 4 := by
    obtain ⟨p,op⟩ := incident (G := G) o
    simp [at_incident_center P o op op,phase,rootWhite]
  have find (k : ℕ) : ∀ {q : Face G} {b : Fin n}, H - dist P o (corner q) = k →
      0 < dist P o (corner q) → FaceHighWedge P o q b →
      ∃ p, FaceStrand P o q p ∧ Via (fun z => dist P o (corner q) < dist P o z) (center b) (corner p) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q b eq pos wedge
      have mod := residue P o (corner q)
      simp only [phase] at mod
      rcases face_first_inward P o wedge with stop|⟨w,adj,stop|⟨p,a⟩⟩
      · have b0 := onlyRoot b stop
        have black := wedge.black
        rw [b0,rootWhite] at black
        contradiction
      · have w0 := onlyRoot w stop
        have low := stop.2 b (G.symmetric _ _ adj)
        rw [w0,oz] at low
        have hi := wedge.high
        omega
      have rise := a.rise
      have rad := triangle_radius P o a.target
      have low := a.whiteLow
      simp [phase,a.white] at rad
      have wh : dist P o (corner q) < dist P o (center w) := by omega
      let region := fun z : Site G => dist P o (corner q) < dist P o z
      have ph : region (corner p) := by unfold region; omega
      have first : Via region (center b) (corner p) :=
        ⟨wedge.high,(Relation.ReflTransGen.single ⟨Spoke.across adj,wedge.high,wh⟩).tail ⟨.back a.target,wh,ph⟩⟩
      rcases a.continues P o rootWhite with peak|⟨u,next⟩
      · exact ⟨p,.extend a (.peak peak),first⟩
      have bound := bounded p
      obtain ⟨t,path,walk⟩ := ih _ (show H - dist P o (corner p) < k by omega) rfl (by omega) next
      have uh : region (center u) := ph.trans next.high
      exact ⟨t,.extend a path,first.1,(first.2.tail ⟨.out next.onFace,ph,uh⟩).trans
        (walk.2.mono (fun _ _ e => ⟨e.1,ph.trans e.2.1,ph.trans e.2.2⟩))⟩
  exact find _ rfl high wedge

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_saddle_high_pair
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_wedge_strand
