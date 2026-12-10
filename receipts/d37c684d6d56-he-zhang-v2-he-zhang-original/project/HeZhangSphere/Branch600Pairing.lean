import HeZhangSphere.Branch600Tracks

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Branch330
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem two_mem {α : Type} {xs : List α} (nd : xs.Nodup) (size : 2 ≤ xs.length) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y := by
  cases xs with
  | nil => simp at size
  | cons x t =>
    cases t with
    | nil => simp at size
    | cons y t =>
      exact ⟨x,by simp,y,by simp,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩

theorem saddle_wedges {q} (s : 2 ≤ arity P r q) :
    (∃ x y, x ≠ y ∧ HighWedge P r q x ∧ HighWedge P r q y) ∨
    (∃ x y, x ≠ y ∧ LowWedge P r q x ∧ LowWedge P r q y) := by
  have cap := caps P r q
  unfold arity at s
  by_cases a : (highs P r q true).length = 0
  · obtain ⟨x,hx,y,hy,ne⟩ := two_mem ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
      (show 2 ≤ (highs P r q false).length by omega)
    have make {b} (hb : b ∈ highs P r q false) : HighWedge P r q b := by
      obtain ⟨bq,black,high⟩ := (high_mem P r).mp hb
      refine ⟨black,bq,high,?_⟩
      intro w t
      have wh : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),black]
      have wq := (touch_ends t).2
      have ne := radial_ne P r wq
      by_contra! h
      have hit := (high_mem P r (q := q)).mpr ⟨wq,wh,by omega⟩
      simp [List.length_eq_zero_iff.mp a] at hit
    exact Or.inl ⟨x,y,ne,make hx,make hy⟩
  · have emp : (lows P r q false).length = 0 := by omega
    obtain ⟨x,hx,y,hy,ne⟩ := two_mem ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
      (show 2 ≤ (lows P r q true).length by omega)
    have make {w} (hw : w ∈ lows P r q true) : LowWedge P r q w := by
      obtain ⟨wq,white,low⟩ : w ∈ q.val ∧ P.part w = true ∧ height P r (center w) < height P r (corner q) := by
        simpa [lows,below,and_assoc] using hw
      refine ⟨wq,white,low,?_⟩
      intro b t
      have bb : P.part b = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),white]
      have bq := (touch_ends t).2
      have n := radial_ne P r bq
      by_contra! lo
      have hit : b ∈ lows P r q false := by simp [lows,below,bq,bb,show height P r (center b) < height P r (corner q) by omega]
      simp [List.length_eq_zero_iff.mp emp] at hit
    exact Or.inr ⟨x,y,ne,make hx,make hy⟩

/-- Two low wedges at one saddle use both distinct root origins. -/
theorem double_wedge_exhausts (sq : r.val.length = 4) {q} (s : 2 ≤ arity P r q) {x y}
    (wx : LowWedge P r q x) (wy : LowWedge P r q y) (xy : x ≠ y)
    {t} (crit : Critical P r t) : t = corner q := by
  obtain ⟨a,ar,ab,ea⟩ := saddle_wedge_on_terminal_arm P r s wx
  obtain ⟨b,br,bb,eb⟩ := saddle_wedge_on_terminal_arm P r s wy
  have ne : a ≠ b := by
    rintro rfl
    exact xy (terminal_unique P r ea eb).2
  obtain ⟨c,k,p,u,route,stop⟩ := critical_stop P r crit
  have base := Arm.base_fan P r route
  let roots := r.val.filter (fun v => !P.part v)
  have mem {v} (vr : v ∈ r.val) (black : P.part v = false) : v ∈ roots := by simp [roots,vr,black]
  have len : roots.length = 2 := by
    have tot := (List.filter_append_perm P.part r.val).length_eq
    have wh := face_whites P r
    simp only [List.length_append] at tot
    unfold roots; omega
  have which : c = a ∨ c = b := by
    by_contra! no
    have nd : [a,b,c].Nodup := by simp [ne,no.1.symm,no.2.symm]
    have le := packing_length _ roots nd (by simp [mem ar ab,mem br bb,mem base.2.1 base.1])
    simp [len] at le
  have done {v z} (e : ArmEnds P r v q z) : StopsAt P r v (corner q) := by
    obtain ⟨k,p,u,rise,a,_⟩ := e
    exact ⟨k,p,u,rise,.integer a s⟩
  have hits : StopsAt P r c t := ⟨k,p,u,route,stop⟩
  rcases which with rfl|rfl
  · exact single_stop P r hits (done ea)
  · exact single_stop P r hits (done eb)

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)

include part ac bc cc qa qb qc ra sq in
theorem peak_needs_fractional_stop {w} (peak : CenterPeak P r w) :
    ∃ v, Critical P r (center v) := by
  classical
  by_contra! none
  have per (x : Fin n) : markedCount P r x + (if x = w then 1 else 0) ≤ selectedDegree P r x + 1 := by
    by_cases eq : x = w
    · subst x; simp [strict_peak_index P r peak]
    have h := (show markedCount P r x ≤ selectedDegree P r x + 1 ∨
        markedCount P r x ≤ selectedDegree P r x + 2 ∧ Critical P r (center x) from by
      cases col : P.part x with
      | false => exact black_local_index P r col
      | true => exact white_local_index P r sq col)
    simpa [eq] using h.resolve_right (fun k => none x k.2)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree] at sum
  have e := marked_euler P r
  have a := (peak_quota P r part ac bc cc qa qb qc ra sq).2.2.2
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have ab := (quota_geometry part ac bc cc qa qb qc).1
  omega

theorem Lands.peak {q u w} (h : Lands P r q u (.fractional w)) : CenterPeak P r w := by cases h <;> assumption

include part ac bc cc qa qb qc ra sq in
theorem saddle_integer_port {q} (s : 2 ≤ arity P r q) :
    ∃ b p w, Lands P r q b (.integer p w) := by
  classical
  by_contra! no
  have only {u} (high : HighWedge P r q u) : ∃ w, Lands P r q u (.fractional w) := by
    obtain ⟨e,h⟩ := Track.lands P r (Track.start s high)
    cases e with
    | integer p w => exact False.elim (no _ _ _ h)
    | fractional w => exact ⟨w,h⟩
  rcases saddle_wedges P r s with ⟨a,b,ne,wa,wb⟩|⟨a,b,ne,wa,wb⟩
  · obtain ⟨u,au⟩ := only wa
    obtain ⟨v,bv⟩ := only wb
    have uv : u ≠ v := by rintro rfl; exact ne (au.unique_origin P r bv).2
    have sub : ({u,v} : Finset (Fin n)) ⊆ fractionalPeaks P r := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_filter.mpr ⟨by simp,au.peak P r⟩
      obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨by simp,bv.peak P r⟩
    have cap := fractional_budget P r part ac bc cc qa qb qc ra sq
    have member : q ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,s⟩
    have pos := Finset.card_pos.mpr ⟨q,member⟩
    have two := Finset.card_le_card sub
    rw [Finset.card_pair uv] at two
    omega
  · obtain ⟨z,hi⟩ := saddle_high_wedge P r s
    obtain ⟨w,arr⟩ := only hi
    obtain ⟨v,crit⟩ := peak_needs_fractional_stop P r part ac bc cc qa qb qc ra sq (arr.peak P r)
    exact Site.noConfusion (double_wedge_exhausts P r sq s wa wb ne crit)

theorem Lands.integer_white {q u p w} (land : Lands P r q u (.integer p w)) :
    w ∈ p.val ∧ P.part w = true := by cases land with | integer _ a _ => exact ⟨a.target,a.white⟩

theorem Track.prepend {q u p b t} (tr : Track P r q u p b) (tail : Strand P r p t) : Strand P r q t := by
  induction tr with
  | start => exact tail
  | step _ a _ ih => exact ih (.extend a tail)

theorem Lands.integer_strand {q u p w} (land : Lands P r q u (.integer p w)) :
    Strand P r q (corner p) := by
  cases land with
  | integer tr a peak => exact tr.prepend P r (.extend a (.peak peak))

include part ac bc cc qa qb qc ra sq in
theorem pair_of_saddles {q t} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t) :
    ∃ p g, p ≠ g ∧ (∃ b w, Lands P r q b (.integer p w)) ∧
      ∃ b w, Lands P r t b (.integer g w) := by
  classical
  have qual {q t} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t) :
      ∃ x y, x ≠ y ∧ HighWedge P r q x ∧ HighWedge P r q y := by
    rcases saddle_wedges P r qs with h|⟨a,b,ab,wa,wb⟩
    · exact h
    exact False.elim (qt (Site.corner.inj (double_wedge_exhausts P r sq qs wa wb ab (t := corner t) ts)).symm)
  obtain ⟨a,b,ab,wa,wb⟩ := qual qs ts qt
  obtain ⟨d,e,de,wd,we⟩ := qual ts qs qt.symm
  have two : 2 ≤ (saddles P r).card := by
    have sub : ({q,t} : Finset (Face G)) ⊆ saddles P r := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_filter.mpr
      exact ⟨by simp,hx.elim (fun h => h ▸ qs) (fun h => h ▸ ts)⟩
    simpa [Finset.card_pair qt] using Finset.card_le_card sub
  have bound := fractional_budget P r part ac bc cc qa qb qc ra sq
  have zero : fractionalPeaks P r = ∅ := Finset.card_eq_zero.mp (by omega)
  have land {s v} (sd : 2 ≤ arity P r s) (vw : HighWedge P r s v) : ∃ p w, Lands P r s v (.integer p w) := by
    obtain ⟨x,hit⟩ := Track.lands P r (Track.start sd vw)
    cases x with
    | integer p w => exact ⟨p,w,hit⟩
    | fractional w =>
      have mem : w ∈ fractionalPeaks P r := Finset.mem_filter.mpr ⟨by simp,hit.peak P r⟩
      simp [zero] at mem
  obtain ⟨p,i,ai⟩ := land qs wa
  obtain ⟨g,j,bj⟩ := land qs wb
  obtain ⟨h,k,dk⟩ := land ts wd
  obtain ⟨l,m,em⟩ := land ts we
  by_cases ph : p = h
  swap
  · exact ⟨p,h,ph,⟨_,_,ai⟩,_,_,dk⟩
  subst h
  by_cases gp : g = p
  swap
  · exact ⟨g,p,gp,⟨_,_,bj⟩,_,_,dk⟩
  subst g
  by_cases pl : p = l
  swap
  · exact ⟨p,l,pl,⟨_,_,ai⟩,_,_,em⟩
  subst l
  have srcNe {s v s' v' i j} (x : Lands P r s v (.integer p i)) (y : Lands P r s' v' (.integer p j))
      (diff : s ≠ s' ∨ v ≠ v') : i ≠ j := by
    rintro rfl
    have same := x.unique_origin P r y
    tauto
  have nd : [i,j,k,m].Nodup := by
    simp [srcNe ai bj (Or.inr ab),srcNe ai dk (Or.inl qt),srcNe ai em (Or.inl qt),
      srcNe bj dk (Or.inl qt),srcNe bj em (Or.inl qt),srcNe dk em (Or.inr de)]
  have inside {s v w} (z : Lands P r s v (.integer p w)) : w ∈ p.val.filter P.part := by
    have v := z.integer_white P r
    simp [v.1,v.2]
  have cap := packing_length _ (p.val.filter P.part) nd (by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro (inside ai) ⟨inside bj,inside dk,inside em⟩)
  have wh := face_whites P p
  have len := (G.facial _ (List.mem_toFinset.mp p.property)).2
  simp at cap
  omega

include part ac bc cc qa qb qc ra sq in
theorem saddle_peak_matching :
    ∃ matchPeak : ↥(saddles P r) → Face G, Function.Injective matchPeak ∧
      ∀ s, ∃ b w, Lands P r s.val b (.integer (matchPeak s) w) := by
  classical
  let S := saddles P r
  have sd (s : ↥S) : 2 ≤ arity P r s.val := (Finset.mem_filter.mp s.property).2
  by_cases two : ∃ a d : ↥S, a ≠ d
  · obtain ⟨a,d,ad⟩ := two
    obtain ⟨p,g,pg,first,last⟩ := pair_of_saddles P r part ac bc cc qa qb qc ra sq
      (sd a) (sd d) (fun e => ad (Subtype.ext e))
    have all (x : ↥S) : x = a ∨ x = d := by
      by_contra! h
      have nd : [x,a,d].Nodup := by simp [h.1,h.2,ad]
      have sz := packing_length _ (Finset.univ : Finset ↥S).toList nd (by simp)
      have bound := saddle_faces_budget P r sq
      change S.card ≤ 2 at bound
      simp at sz
      omega
    refine ⟨fun x => if x = a then p else g,?_,?_⟩
    · intro x y eq
      rcases all x with hx|hx <;> rcases all y with hy|hy <;> rw [hx,hy] at eq ⊢ <;> first | rfl | simp [ad.symm,pg,pg.symm] at eq
    · intro x
      rcases all x with hx|hx
      · simpa only [hx,if_pos rfl] using first
      · simpa only [hx,if_neg ad.symm] using last
  · have one (x y : ↥S) : x = y := Classical.byContradiction (fun h => two ⟨x,y,h⟩)
    have single (x : ↥S) : ∃ p, ∃ b w, Lands P r x.val b (.integer p w) := by
      obtain ⟨b,p,w,land⟩ := saddle_integer_port P r part ac bc cc qa qb qc ra sq (sd x)
      exact ⟨p,b,w,land⟩
    exact ⟨fun x => (single x).choose,fun {_ _} _ => one _ _,fun x => (single x).choose_spec⟩

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.saddle_peak_matching
