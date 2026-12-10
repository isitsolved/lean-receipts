import HeZhangSphere.Takeover330CompleteLastArcs

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private Fold.in_lows from HeZhangSphere.FoldSaddle
open private face_at from HeZhangSphere.Branch330MainPathCaps
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Every black centroid at a double integer saddle belongs to its
original strict upper rim. -/
theorem saddle_all_black_high
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (integer : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v)) :
    ∀ b ∈ t.val, P.part b = false → height P r (corner t) < height P r (center b) := by
  obtain ⟨w,wt,white,hi⟩ := pure_integer_saddle_high_white P r
    part ac bc cc qa qb qc ra sq integer none
  have up := List.length_pos_of_mem ((high_mem P r).mpr ⟨wt,white,hi⟩)
  obtain ⟨counts,bound⟩ := caps P r t
  unfold arity at integer
  have zero : (lows P r t false).length = 0 := by omega
  intro b bt black
  apply lt_of_le_of_ne _ (Ne.symm (radial_ne P r bt))
  apply Nat.le_of_not_lt
  intro low
  have pos := List.length_pos_of_mem ((Fold.in_lows P r).mpr ⟨bt,black,low⟩)
  omega

/-- A corner of the last lower layer cannot be adjacent to the saddle
itself. At its higher contacts, the two original caps are distinct. -/
theorem last_lower_not_adjacent_to_saddle
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (integer : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {g : Face G} {h : ℕ}
    (gh : height P r (corner g) = 6*h) (th : height P r (corner t) = 6*(h+1)) :
    ¬Adjacent g t := by
  intro edge
  obtain ⟨dart,gd,td⟩ := edge
  let e := undirected dart
  have eq : sides e = {g,t} := by change sides (undirected dart) = _; rw [dart_sides,gd,td]
  obtain ⟨xg,yg⟩ := side_contains (show g ∈ sides e by rw [eq]; simp)
  obtain ⟨xt,yt⟩ := side_contains (show t ∈ sides e by rw [eq]; simp)
  have incompatible {v : Fin n} (vg : v ∈ g.val) (vt : v ∈ t.val) (black : P.part v = false) : False := by
    have hi := saddle_all_black_high part ac bc cc qa qb qc ra sq integer none v vt black
    have rad := height_of_radius P r vg
    simp [phase,black] at rad
    omega
  cases xBlack : P.part (src G e)
  · exact incompatible xg xt xBlack
  have flip : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
  exact incompatible yg yt (by simp [flip,xBlack])

/-- A high white at a cutoff finds at least one higher incident
corner. Their original upper cap agrees whenever there are two. -/
theorem last_lower_white_has_upper
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (integer : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {g : Face G} {w : Fin n} {h : ℕ} (gh : height P r (corner g) = 6*h)
    (th : height P r (corner t) = 6*(h+1))
    (wg : w ∈ g.val) (white : P.part w = true)
    (up : height P r (corner g) < height P r (center w)) :
    ∃ q : Face G, w ∈ q.val ∧ height P r (corner q) = height P r (corner t) ∧ q ≠ t := by
  obtain ⟨a,aA,wa⟩ := face_at part (fun f ht => by simp [ht]) ac w
  obtain ⟨b,bB,wb⟩ := face_at part (fun f ht => by simp [ht]) bc w
  have rad := height_of_radius P r wg
  have arad := height_of_radius P r wa
  have brad := height_of_radius P r wb
  simp [phase,white] at rad arad brad
  have aOr : height P r (corner a) = 6*h ∨ height P r (corner a) = 6*(h+1) := by omega
  have bOr : height P r (corner b) = 6*h ∨ height P r (corner b) = 6*(h+1) := by omega
  have higher : ∃ q : Face G, w ∈ q.val ∧ height P r (corner q) = height P r (corner t) := by
    rcases aOr with ae|ae
    · rcases bOr with be|be
      · have bad := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
          aA bB wa wb white (by omega)
        exact (bad (ae.trans be.symm)).elim
      · exact ⟨b,wb,be.trans th.symm⟩
    · exact ⟨a,wa,ae.trans th.symm⟩
  obtain ⟨q,wq,qh⟩ := higher
  have gq : g ≠ q := by intro eq; rw [eq,qh,th] at gh; omega
  have edge := Disk.adjacent_of_incident_faces wg wq gq
  exact ⟨q,wq,qh,fun eq => last_lower_not_adjacent_to_saddle part ac bc cc qa qb qc ra sq
    integer none gh th (eq ▸ edge)⟩

/-- Above the root, a regular cutoff face with two high whites owns
one of the full ears on that cutoff. -/
theorem last_lower_two_high_whites_have_ear
    {g : Face G} {h : ℕ} (positive : 0 < h) (gh : height P r (corner g) = 6*h)
    (regular : arity P r g = 1) {u v : Fin n} (uv : u ≠ v)
    (uHi : u ∈ highs P r g true) (vHi : v ∈ highs P r g true) :
    ∃ w ∈ g.val, FullEar P r h w := by
  obtain ⟨ug,uw,uh⟩ := (high_mem P r).mp uHi
  obtain ⟨vg,vw,vh⟩ := (high_mem P r).mp vHi
  have highBlack {b : Fin n} (bg : b ∈ g.val) (black : P.part b = false) :=
    all_black_high P r ug vg uv uw vw uh vh bg black
  have noBlack : lows P r g false = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b bm
    obtain ⟨bg,black,lo⟩ := (Fold.in_lows P r).mp bm
    exact (not_lt_of_gt (highBlack bg black)) lo
  have lowOne : (lows P r g true).length = 1 := by simpa [arity,noBlack] using regular
  obtain ⟨w,wm⟩ := List.exists_mem_of_length_pos (show 0 < (lows P r g true).length by omega)
  obtain ⟨wg,white,lo⟩ := (Fold.in_lows P r).mp wm
  have wedge : LowWedge P r g w := by
    refine ⟨wg,white,lo,fun x wxt => ?_⟩
    have black : P.part x = false := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) wxt),white]
    exact highBlack (touch_ends wxt).2 black
  exact ⟨w,wg,full_ear_of_low_wedge gh wedge⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_all_black_high
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_not_adjacent_to_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_white_has_upper
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_two_high_whites_have_ear
