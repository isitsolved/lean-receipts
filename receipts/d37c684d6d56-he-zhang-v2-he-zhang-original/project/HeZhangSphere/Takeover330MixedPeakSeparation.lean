import HeZhangSphere.Takeover330MixedAnchorBlack

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private mixed_a_peak_unique from HeZhangSphere.Branch330MixedPeakAbove
open private b_peak_unique from HeZhangSphere.Branch330MixedPeak

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)

private theorem origin_wedge {s p : Face G} {b v : Fin n} (tr : Track P r s b p v) :
    HighWedge P r s b := by
  induction tr with
  | start _ hi => exact hi
  | step _ _ _ ih => exact ih

include part ac bc cc qa qb qc ra sq

/-- The nonroot A peak and the fractional peak lie in the two distinct
strict upper components of the integer saddle. -/
theorem mixed_integer_and_fractional_peaks_separate
    {s a : Face G} {w x : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (aA : a.val ∈ A) (ar : a ≠ r) (aZero : arity P r a = 0)
    (peak : CenterPeak P r x) :
    ¬Via (fun t => height P r (corner s) < height P r t) (corner a) (center x) := by
  classical
  intro path
  obtain ⟨b,p,y,land⟩ := integer_port P r part ac bc cc qa qb qc ra sq saddle
  have wedge : HighWedge P r s b := by
    cases land with
    | integer tr _ _ => exact origin_wedge P r tr
  obtain ⟨b',other,above⟩ : ∃ b' : Fin n, b' ≠ b ∧ HighWedge P r s b' := by
    rcases saddle_wedges P r saddle with ⟨i,j,ij,hi,hj⟩|⟨i,j,ij,li,lj⟩
    · by_cases e : i = b
      · exact ⟨j,fun e' => ij (e.trans e'.symm),hj⟩
      · exact ⟨i,e,hi⟩
    · cases double_wedge_exhausts P r sq saddle li lj ij frac
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root : c s = c r := saddle_root_color P r c proper saddle
  have belongs {p : Face G} {b y : Fin n} (l : Lands P r s b (.integer p y)) :
      p.val ∈ A ∧ p ≠ r ∧ arity P r p = 0 := by
    have data := (l.integer_strand P r).endpoint P r c proper
    have pa := main_class_A_iff.mp (data.1.trans (root.trans (main_class_A_iff.mpr ra)))
    have pr := (l.integer_data P r c proper).1
    exact ⟨pa,pr,data.2⟩
  obtain ⟨pA,pr,p0⟩ := belongs land
  have pa := mixed_a_peak_unique P r part ac bc cc qa qb qc ra sq saddle frac pA aA pr ar p0 aZero
  obtain ⟨e,l⟩ := Track.lands P r (Track.start saddle above)
  cases e with
  | integer q z =>
    obtain ⟨qA,qr,q0⟩ := belongs l
    have pq := mixed_a_peak_unique P r part ac bc cc qa qb qc ra sq saddle frac pA qA pr qr p0 q0
    exact (Branch222.distinct_landings P r wedge above other.symm land l (congrArg corner pq))
  | fractional v =>
    have unique := unique_fractional_peak P r part ac bc cc qa qb qc ra sq
      (mixed_fractional_saddle_unique P r sq saddle frac) (l.peak P r) peak
    have first := Branch222.landing_above P r land
    have second := Branch222.landing_above P r l
    have path' : Via (fun t => height P r (corner s) < height P r t) (corner p) (center v) :=
      pa.symm ▸ unique.symm ▸ path
    exact Branch222.integer_split P r wedge above other.symm
      ⟨first.1,first.2.trans (path'.2.trans (via_symm second).2)⟩

/-- The B peak and fractional maximum communicate above the integer
saddle when the actual fractional source lies in a later band. -/
theorem mixed_B_peak_reaches_fractional_peak
    {s p : Face G} {w : Fin n} (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (pB : p.val ∈ B) (p0 : arity P r p = 0)
    (before : height P r (corner s) < 6*level P r w) :
    ∃ v : Fin n, CenterPeak P r v ∧
      Via (fun t => height P r (corner s) < height P r t) (corner p) (center v) := by
  classical
  let U (t : Site G) := height P r (corner s) < height P r t
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have unique := mixed_fractional_saddle_unique P r sq saddle frac
  have finish {u g q : Face G} {x : Fin n} (xu : x ∈ u.val) (xg : x ∈ g.val)
      (uRoot : c u = c r) (ug : u ≠ g)
      (highU : U (corner u)) (highX : U (center x)) (highG : U (corner g))
      (arm : Strand P r g (corner q))
      (terminal : Third P r u w ∨ ∃ b t, TwoThirds P r u b w t) :
      ∃ v : Fin n, CenterPeak P r v ∧ Via U (corner p) (center v) := by
    have cDiff : c g ≠ c r := fun eq =>
      ug (around_distinct G c proper xu xg (uRoot.trans eq.symm))
    obtain ⟨same,q0⟩ := arm.endpoint P r c proper
    have qNoA : q.val ∉ A := fun a => cDiff (same.symm.trans
      ((main_class_A_iff.mpr a).trans (main_class_A_iff.mpr ra).symm))
    have qNoC : q.val ∉ C := by
      intro mem
      have profile := (exact_profile P r part ac bc cc qa qb qc ra sq).1
      have vacancy : valence P r q.val = 0 := by simpa [valence,List.mem_toFinset.mp q.property] using q0
      exact List.count_eq_zero.mp profile (List.mem_map.mpr ⟨q.val,mem,vacancy⟩)
    have qB : q.val ∈ B := by
      simpa [List.mem_append,qNoA,qNoC] using part.mem_iff.mpr (List.mem_toFinset.mp q.property)
    have sameP := b_peak_unique P r part ac bc cc qa qb qc ra sq qB pB q0 p0
    subst q
    have fromU : Via U (corner u) (corner p) :=
      ⟨highU,((Relation.ReflTransGen.single ⟨Spoke.out xu,highU,highX⟩).tail
        ⟨Spoke.back xg,highX,highG⟩).trans (strand_above P r arm highG).2⟩
    obtain ⟨v,vPeak,trail⟩ := mixed_fractional_terminal_path P r part ac bc cc qa qb qc ra sq terminal
    have hi (t : Site G) (ht : t = corner u ∨ height P r (corner u) < height P r t) : U t :=
      ht.elim (fun eq => eq.symm ▸ highU) (fun gt => highU.trans gt)
    exact ⟨v,vPeak,(via_symm fromU).1,(via_symm fromU).2.trans
      (trail.2.mono (fun a b ⟨edge,ha,hb⟩ => ⟨edge,hi a ha,hi b hb⟩))⟩
  rcases frac with ⟨u,th⟩|⟨u,b,t,th⟩
  · obtain ⟨x,g,q,touch,xg,wg,rise,arm⟩ := single_third_arm P r part ac bc cc qa qb qc ra sq th unique
    obtain ⟨_,_,_,_,wedge,_⟩ := third_terminal P r th
    have uh : U (corner u) := by
      have sides := third_side_high P r th touch
      have h := height_mod P r (corner u)
      simp [phase] at h
      unfold U level at *
      omega
    have xh : U (center x) := uh.trans (th.rise x touch)
    have gh : U (corner g) := by unfold U at *; omega
    exact finish (touch_ends touch).2 xg (wedge_color P r c proper wedge)
      (fun e => wg (e ▸ th.incident)) uh xh gh arm (.inl th)
  · obtain ⟨g,q,bg,wg,arm⟩ := single_two_thirds_arm P r part ac bc cc qa qb qc ra sq th unique
    have ug : u ≠ g := fun e => th.outside (e ▸ wg)
    have rise := th.fan.2.2 g bg ug.symm
    have uh : U (corner u) := by
      obtain ⟨_,_,_,uh,wh⟩ := two_thirds_trace P r th
      unfold U level at *
      omega
    have bh : U (center b) := uh.trans (fan_black_high P r th.fan b th.fan.2.1 th.fan.1)
    have gh : U (corner g) := by unfold U at *; omega
    exact finish th.fan.2.1 bg (fan_root_color P r c proper th.fan) ug uh bh gh arm (.inr ⟨b,t,th⟩)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_and_fractional_peaks_separate
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_B_peak_reaches_fractional_peak
