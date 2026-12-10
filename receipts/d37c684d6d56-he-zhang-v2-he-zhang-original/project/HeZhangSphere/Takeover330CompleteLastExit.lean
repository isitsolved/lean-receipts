import HeZhangSphere.Takeover330CompleteLastCount

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private three_at neighbor_face_gap from HeZhangSphere.Branch330MainPathCaps

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- If the removed old AB slot feeds an ordinary saddle C star on the
retained B cap, the C corner after its omitted B head is also omitted.
Keeping it would make that B head the only omitted face at the cutoff,
and its two rising faces already belong to the retained cap. -/
theorem PureIntegerCapped.last_lower_removed_ordinary_excludes_following_C
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (last : 6*(i.val+2) = height P r (corner t)) (aFalse : s d.peaks.aPeak = false)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {q g : Face G} (J : CStarFrame P r q A B) (F : CStarFrame P r g A B)
    (qC : q.val ∈ C) (gC : g.val ∈ C)
    (qKept : s q = true) (riseKept : s F.aRise.other = true)
    (qh : height P r (corner q) = height P r (corner t))
    (gh : height P r (corner g) = 6*(i.val+1))
    (aDrop : height P r (corner J.aDrop.other) = 6*(i.val+1))
    (bDrop : height P r (corner J.bDrop.other) = 6*(i.val+1))
    (headDrop : J.bDrop.other = head d.orientation (p.path.removed i))
    (join : F.bIn.other = J.bDrop.other) :
    s g = false := by
  classical
  let Q := d.orientation
  let h := i.val+1
  let b := head Q (p.path.removed i)
  have dropHead : J.bDrop.other = b := headDrop
  have bh : height P r (corner b) = 6*h := dropHead ▸ bDrop
  have bB : b.val ∈ B := dropHead ▸ J.bDropB
  have regular : arity P r b = 1 := by
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have nz : arity P r b ≠ 0 := by
      intro eq
      have aH := d.peaks.aAbove
      have bH := d.peaks.bAbove
      have lt := low.lower
      rcases (d.peaks.vacancies b).mp eq with eq|eq|eq
      · rw [eq,root_height] at bh; unfold h at bh; omega
      · rw [eq] at bh; unfold h at bh; omega
      · rw [eq] at bh; unfold h at bh; omega
    have small : ¬2 ≤ arity P r b := by
      intro many
      have eq := unique b many
      have h' := eq ▸ bh
      have lt := low.lower
      unfold h at h'
      omega
    omega
  cases kept : s g
  · rfl
  exfalso
  have qH : height P r (corner q) = 6*(h+1) := by unfold h; omega
  have unit : arity P r F.bIn.other = 1 := by rw [join,headDrop]; exact regular
  obtain ⟨⟨_,_⟩,w,wOld,wA,wq,white,onlyWhite⟩ :=
    F.upper_drop_reaches_following_A_rise_with_white J part ac bc cc qa qb qc ra sq none qC
      gh qH aDrop join.symm unit
  have wb : w ∈ b.val := (join.trans dropHead) ▸ wOld
  have differs (z : Face G) (zHigh : 6*h < height P r (corner z))
      (edge : Adjacent b z) : s z = true := by
    obtain ⟨dart,left,right⟩ := edge
    have sidesEq : sides (undirected dart) = {b,z} := by rw [dart_sides,left,right]
    obtain ⟨xb,yb⟩ := side_contains (show b ∈ sides (undirected dart) by rw [sidesEq]; simp)
    obtain ⟨xz,yz⟩ := side_contains (show z ∈ sides (undirected dart) by rw [sidesEq]; simp)
    let e := undirected dart
    have flip : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
    obtain ⟨v,vb,vz,whiteV⟩ : ∃ v, v ∈ b.val ∧ v ∈ z.val ∧ P.part v = true := by
      cases col : P.part (src G e)
      · exact ⟨dst G e,yb,yz,by simpa [col] using flip⟩
      · exact ⟨src G e,xb,xz,col⟩
    have highV : height P r (corner F.bIn.other) < height P r (center v) := by
      have rad := height_of_radius P r vz
      have mod := height_mod P r (corner z)
      rw [join,headDrop]
      change height P r (corner b) < _
      rw [bh]
      simp [phase,whiteV] at rad mod
      omega
    have vOld : v ∈ F.bIn.other.val := by rw [join,headDrop]; exact vb
    have eq := onlyWhite v vOld whiteV highV
    rcases three_at part ac bc cc F.aRiseA bB qC wA wb wq (eq ▸ vz) with eq|eq|eq
    · exact eq.symm ▸ riseKept
    · exact (Nat.not_lt_of_ge bh.le (eq ▸ zHigh)).elim
    · exact eq.symm ▸ qKept
  have FH := F.integer_heights part ac bc cc qa qb qc ra sq none
  obtain ⟨⟨et,eh⟩,_⟩ := F.oriented_ports part gC d.cyclic
  have gArc : MainLayerArc P Q r h b g :=
    ⟨F.bIn.edge,main_layer_of_selected P r FH.bInSelected (f := g)
      (by rw [F.bIn.sidesEq]; simp) gh,et.trans (join.trans headDrop),eh⟩
  obtain ⟨L,lo,hi,split,off,on,_⟩ := low.opened
  have loOne : lo = [b] := by
    cases lo with
    | nil =>
      have bm := (L.complete b).mpr bh
      rw [split,List.nil_append] at bm
      exact (Bool.false_ne_true (outH.symm.trans (on b bm))).elim
    | cons a rest =>
      have first := L.first
      rw [split] at first
      simp only [List.cons_append,List.head?_cons,Option.some.injEq] at first
      change a = b at first
      subst a
      cases rest with
      | nil => rfl
      | cons c rest =>
        have chain := L.chain
        rw [split] at chain
        have next : MainLayerArc P Q r h b c :=
          (List.chain'_cons.mp (List.chain'_append.mp chain).1).1
        have eq := next.head_unique d.compatible regular bh gArc
        have cFalse := off c (by simp)
        exact (Bool.false_ne_true (cFalse.symm.trans (eq.symm ▸ kept))).elim
  have unique (f : Face G) (fh : height P r (corner f) = 6*h) (fs : s f = false) : f = b := by
    have mem := (L.complete f).mpr fh
    rw [split,List.mem_append,loOne,List.mem_singleton] at mem
    exact mem.resolve_right (fun inHi => Bool.false_ne_true (fs.symm.trans (on f inHi)))
  have root : s r = false := low.below r (by rw [root_height]; omega)
  have walk := cf r root d.peaks.aPeak aFalse
  have allLow {a : Face G} (walk : Inside (fun x => s x = false) r a) :
      height P r (corner a) ≤ 6*h := by
    induction walk with
    | nil => rw [root_height]; omega
    | @snoc p q prev pq side ih =>
      by_cases gt : 6*h < height P r (corner q)
      · have ph : height P r (corner p) = 6*h := by
          obtain ⟨dart,lp,rq⟩ := pq
          have sideEq : sides (undirected dart) = {p,q} := by rw [dart_sides,lp,rq]
          have xp := (side_contains (show p ∈ sides (undirected dart) by rw [sideEq]; simp)).1
          have xq := (side_contains (show q ∈ sides (undirected dart) by rw [sideEq]; simp)).1
          have gap := (neighbor_face_gap P r xp xq).2
          have mod := height_mod P r (corner p)
          have mod' := height_mod P r (corner q)
          simp [phase] at mod mod'
          omega
        have eq := unique p ph prev.last
        exact (Bool.false_ne_true (side.symm.trans (differs q gt (eq ▸ pq)))).elim
      · exact le_of_not_gt gt
  have bound := allLow walk
  have peak := d.peaks.aAbove
  unfold h at bound
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_removed_ordinary_excludes_following_C
