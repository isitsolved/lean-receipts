import HeZhangSphere.Branch330IntegerRoute
import HeZhangSphere.Branch330IntegerUpperRoute
import HeZhangSphere.Branch330IntegerLargeCapRepair
import HeZhangSphere.Branch330IntegerFirstLevel
import HeZhangSphere.Parallel330IntegerBands

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P Q : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

theorem IntegerPeakPair.extend_route_to_peak {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {f : Fin n → ℚ} (uses : InwardUses P r t f)
    (fixed : ∀ x, level P r x < height P r (corner t)/6 → f x = initial P r x)
    {h : ℕ} {a b : Face G} (route : IntegerRoute P Q r A B f h a)
    (ah : height P r (corner a) = 6*(h+1))
    (allowed : a = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a) (corner peaks.bPeak))
    (rise : MainArc Q a b) (bB : b.val ∈ B) (bh : height P r (corner b) = 6*(h+2))
    (pathB : Via (fun s => height P r (corner t) < height P r s) (corner b) (corner peaks.bPeak)) :
    ∃ (j : ℕ) (a' : Face G), Nonempty (IntegerRoute P Q r A B f j a') ∧
      height P r (corner a') = 6*(j+1) ∧ height P r (corner peaks.bPeak) = 6*(j+2) ∧
      (a' = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a') (corner peaks.bPeak)) ∧
      MainArc Q a' peaks.bPeak := by
  let Target := ∃ (j : ℕ) (a' : Face G), Nonempty (IntegerRoute P Q r A B f j a') ∧
    height P r (corner a') = 6*(j+1) ∧ height P r (corner peaks.bPeak) = 6*(j+2) ∧
    (a' = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a') (corner peaks.bPeak)) ∧
    MainArc Q a' peaks.bPeak
  have go (remaining : ℕ) : ∀ (i : ℕ) (a b : Face G),
      height P r (corner peaks.bPeak) - height P r (corner b) = remaining →
      IntegerRoute P Q r A B f i a → height P r (corner a) = 6*(i+1) →
      (a = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a) (corner peaks.bPeak)) →
      MainArc Q a b → b.val ∈ B → height P r (corner b) = 6*(i+2) →
      Via (fun s => height P r (corner t) < height P r s) (corner b) (corner peaks.bPeak) → Target := by
    induction remaining using Nat.strong_induction_on with
    | h remaining ih =>
      intro i a b rem route aLev allowed rise bB bLev bToPeak
      by_cases ends : b = peaks.bPeak
      · subst b
        exact ⟨i,a,⟨route⟩,aLev,bLev,allowed,rise⟩
      have strict := (peaks.bPeak_strict_bound P r
        (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) bToPeak).resolve_left
        (fun eq => ends (Site.corner.inj eq))
      obtain ⟨e,d,a',b',ep,ea,eb,a'A,b'B,da,db,b'Lev,b'Path⟩ :=
        peaks.upper_AB_step P Q r part ac bc cc qa qb qc ra sq integer none orient step bB bLev ends bToPeak
      have eS : sides e = {a',b} := by rw [main_sides Q e,ea,eb]
      have bSide : b ∈ sides e := by rw [eS]; simp
      have aSide : a' ∈ sides e := by rw [eS]; simp
      have a'H := positive_arc_layer P r (i+2) ep a' aSide
      have rel : height P r (corner a') = 6*(i+1+1) := a'H
      have a'B : Via (fun s => height P r (corner t) < height P r s) (corner a') (corner peaks.bPeak) := by
        have av := (side_contains aSide).1
        have bv := (side_contains bSide).1
        have hi : height P r (corner t) < height P r (corner a') := by rw [a'H,←bLev]; exact bToPeak.1
        have rim := peaks.rim_in_B_component P r bToPeak bv
        exact ⟨hi,(Relation.ReflTransGen.single ⟨Spoke.out av,hi,rim.1⟩).trans rim.2⟩
      have fixedOn (v) (vb : v ∈ b.val) : f v = initial P r v :=
        peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq integer none uses fixed
          (peaks.rim_in_B_component P r bToPeak vb)
      have newHit : 0 < load P (integerSection f (i+2)) e := by
        rwa [integer_section_unchanged P r fixedOn bSide]
      let newRoute := route.snoc e a'A (eb.symm ▸ bB) newHit ea (eb.symm ▸ rise)
      have newLev : height P r (corner b') = 6*(i+1+2) := b'Lev
      have decreasing : height P r (corner peaks.bPeak) - height P r (corner b') < remaining := by
        omega
      exact ih _ decreasing (i+1) a' b' rfl newRoute rel (.inr a'B) ⟨d,da,db⟩ b'B newLev b'Path
  exact go _ h a b rfl route ah allowed rise bB bh pathB

/-- The actual integer repair and the ascending route which closes its two
vacancies. The last arc reaches the B peak through either the saddle
itself or a strict B-component A face. -/
structure PureIntegerRoute (r t : Face G) (A B : List (List (Fin n))) where
  peaks : IntegerPeakPair P r t A B
  f : Fin n → ℚ
  binary : Binary P f
  cost : (supp P f).card + 3 = 2*A.length+B.length
  fixed : ∀ x, level P r x < height P r (corner t)/6 → f x = initial P r x
  bands : InwardBands P r f
  uses : InwardUses P r t f
  strand : Strand P r t (corner peaks.aPeak)
  first : ∃ d b w, Inward P r t d b w ∧
    ∀ x, level P r x = height P r (corner t)/6 →
      f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)
  occupied : ∀ g, occupancyQ P f g = if g = r ∨ g = peaks.bPeak then 0 else 1
  orientation : Bipartition G
  compatible : orientation = P ∨ orientation = reverseMainOrientation P
  cyclic : ∀ e, classColor A B (head orientation e) = classColor A B (tail orientation e)+1
  top : ℕ
  exit : Face G
  route : IntegerRoute P orientation r A B f top exit
  exit_height : height P r (corner exit) = 6*(top+1)
  peak_height : height P r (corner peaks.bPeak) = 6*(top+2)
  exit_component : exit = t ∨
    Via (fun s => height P r (corner t) < height P r s) (corner exit) (corner peaks.bPeak)
  last : MainArc orientation exit peaks.bPeak

theorem pure_integer_route
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x)) :
    Nonempty (PureIntegerRoute P r t A B) := by
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq integer none
  obtain ⟨p,a,f,pB,pr,p0,aA,tall,bin,cost,fixed,bands,uses,strand,first,occ⟩ :=
    integer_only_banded_occupancy P r part ac bc cc qa qb qc ra sq integer none
  have pEq : p = peaks.bPeak := by
    rcases (peaks.vacancies p |>.mp p0).resolve_left pr with eq|eq
    · exact (main_A_not_B part peaks.aColor (eq ▸ pB)).elim
    · exact eq
  have a0 := (strand.endpoint P r (classColor A B) (classColor_proper part ac bc cc)).2
  have ar : a ≠ r := by intro eq; rw [eq,root_height] at tall; omega
  have aEq : a = peaks.aPeak := by
    rcases (peaks.vacancies a |>.mp a0).resolve_left ar with eq|eq
    · exact eq
    · exact (main_A_not_B part aA (eq.symm ▸ peaks.bColor)).elim
  rw [aEq] at strand
  rw [pEq] at occ
  obtain ⟨Q,orient,step⟩ := increasing_main_orientation P (classColor A B) (classColor_proper part ac bc cc)
  have after := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none integer
  have tm := height_mod P r (corner t)
  simp [phase] at tm
  let k := height P r (corner t)/6-2
  have tLev : height P r (corner t) = 6*(k+2) := by dsimp [k]; omega
  have ht : height P r (corner t)/6 = k+2 := by omega
  obtain ⟨d,b,w,mv,values⟩ := first
  have low (x) (hx : level P r x < (k+1)+1) : f x = initial P r x := fixed x (by omega)
  have initialBand (x) (hx : level P r x = (k+1)+1) :
    f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0) :=
    values x (by omega)
  obtain ⟨a₀,q,u,v,z,e,a₀A,qB,fan,_,a₀H,aq,et,eq,_,_,_,_,_,_,kept⟩ :=
    integer_large_saddle_entry P Q r part ac bc cc qa qb qc ra sq step none tLev integer mv
      peaks bands low initialBand
  have peakOnly (g : Face G) (gr : g ≠ r) (zero : arity P r g = 0) :
      g = peaks.aPeak ∨ g = peaks.bPeak := ((peaks.vacancies g).mp zero).resolve_left gr
  obtain ⟨ray,_⟩ := integer_low_ray_to_saddle P Q r part ac bc cc qa qb qc ra sq orient step none
    integer tLev fan a₀A a₀H peakOnly (peaks.bridge_at_saddle P r)
  have retained (i : Fin (k+1)) : 0 < load P (integerSection f (i.val+1)) (ray.removed i) := by
    have side : tail Q (ray.removed i) ∈ sides (ray.removed i) := by rw [main_sides Q]; simp
    have positive := (ray.port i).2.2
    have gh := positive_arc_layer P r _ positive _ side
    have rim (x) (hx : x ∈ (tail Q (ray.removed i)).val) : f x = initial P r x :=
      low x (by have := integral_corner_rim_level_le P r gh hx; have := i.isLt; omega)
    rwa [integer_section_unchanged P r rim side]
  have tA := main_class_A_iff.mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) integer).trans (main_class_A_iff.mpr ra))
  have atT : IntegerRoute P Q r A B f (k+1) t :=
    (ray.integerRoute retained).snoc e tA (eq.symm ▸ qB) kept et
      (eq.symm ▸ aq)
  obtain ⟨x,b₀,re,xt,xW,xH,b₀B,xb₀,_,reSides,b₀H⟩ :=
    pure_integer_saddle_rising_AB P r part ac bc cc qa qb qc ra sq integer none
  obtain ⟨rst,rsb⟩ := main_oriented_edge Q step reSides (main_class_A_iff.mpr tA)
    (by simpa using main_class_B part b₀B)
  have b₀high : height P r (corner t) < height P r (corner b₀) := by omega
  have b₀path := peaks.bViaOfIncident P r xb₀ b₀high (peaks.highWhiteToB x xt xW xH)
  have b₀level : height P r (corner b₀) = 6*(k+1+2) := by omega
  obtain ⟨j,a',⟨route⟩,a'H,pH,available,terminal⟩ :=
    peaks.extend_route_to_peak P Q r part ac bc cc qa qb qc ra sq integer none orient step uses fixed
      atT tLev (.inl rfl) ⟨re,rst,rsb⟩ b₀B b₀level b₀path
  exact ⟨⟨peaks,f,bin,cost,fixed,bands,uses,strand,⟨d,b,w,mv,values⟩,occ,Q,orient,step,j,a',route,
    a'H,pH,available,terminal⟩⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.extend_route_to_peak
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_route
