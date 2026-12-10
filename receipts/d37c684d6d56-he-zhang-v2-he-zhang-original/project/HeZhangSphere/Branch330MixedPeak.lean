import HeZhangSphere.Branch330First

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)

include part ac bc cc qa qb qc ra sq in
private theorem b_peak_unique {p q : Face G} (pB : p.val ∈ B) (qB : q.val ∈ B)
    (pz : arity P r p = 0) (qz : arity P r q = 0) : p = q := by
  classical
  let L := B.filter (fun f => valence P r f == 0)
  have count := (exact_profile P r part ac bc cc qa qb qc ra sq).2.1
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter] at count
  have len : L.length = 1 := count
  obtain ⟨f,hs⟩ := List.length_eq_one_iff.mp len
  have mem {g : Face G} (gm : g.val ∈ B) (gz : arity P r g = 0) : g.val = f := by
    have zero : valence P r g.val = 0 := by simpa [valence,List.mem_toFinset.mp g.property] using gz
    have hg : g.val ∈ L := by simp [L,gm,zero]
    simpa [hs] using hg
  exact Subtype.ext ((mem pB pz).trans (mem qB qz).symm)

include part ac bc cc qa qb qc ra sq in
private theorem third_has_higher_peak {u : Face G} {w : Fin n} (third : Third P r u w) :
    ∃ x : Fin n, CenterPeak P r x ∧ height P r (center w) < height P r (center x) := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨_,_,_,_,wedge,_⟩ := third_terminal P r third
  have uCol : c u = 0 := (wedge_color P r c proper wedge).trans (by simp [c,classColor,ra])
  have noC {p : Face G} (pz : arity P r p = 0) : p.val ∉ C := by
    intro pC
    have count := (exact_profile P r part ac bc cc qa qb qc ra sq).1
    have zero : valence P r p.val = 0 := by simpa [valence,List.mem_toFinset.mp p.property] using pz
    exact List.count_eq_zero.mp count (List.mem_map.mpr ⟨p.val,pC,zero⟩)
  let upper (t : Site G) := height P r (center w) < height P r t
  have arm_to_B {g p : Face G} {z : Fin n} (tz : Touch u.val w z)
      (zg : z ∈ g.val) (wg : w ∉ g.val)
      (rise : height P r (corner g) = height P r (corner u)+6)
      (arm : Strand P r g (corner p)) :
      p.val ∈ B ∧ arity P r p = 0 ∧ Via upper (center z) (corner p) := by
    have notA : c g ≠ 0 := by
      intro zero
      have gu := around_distinct G c proper zg (touch_ends tz).2 (zero.trans uCol.symm)
      exact wg (gu.symm ▸ third.incident)
    obtain ⟨same,p0⟩ := arm.endpoint P r c proper
    have pNoA : p.val ∉ A := by
      intro pA
      exact notA (same.symm.trans (by simp [c,classColor,pA]))
    have pB : p.val ∈ B := by
      simpa [List.mem_append,pNoA,noC p0] using part.mem_iff.mpr (List.mem_toFinset.mp p.property)
    obtain ⟨hw,hz⟩ := third_side_high P r third tz
    have gHigh : upper (corner g) := by dsimp only [upper]; omega
    have zHigh : upper (center z) := by dsimp only [upper]; omega
    have first := Relation.ReflTransGen.single (r := fun a b => Spoke a b ∧ upper a ∧ upper b)
      (show _ ∧ _ ∧ _ from ⟨Spoke.back zg,zHigh,gHigh⟩)
    exact ⟨pB,p0,zHigh,first.trans (strand_above P r arm gHigh).2⟩
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp u.property) third.incident
  rcases follow_side P r third ti with ⟨x,xPeak,path⟩|⟨g,p,ig,wg,rise,arm⟩
  · exact ⟨x,xPeak,(via_symm path).1⟩
  rcases follow_side P r third tj with ⟨x,xPeak,path⟩|⟨g',p',jg',wg',rise',arm'⟩
  · exact ⟨x,xPeak,(via_symm path).1⟩
  obtain ⟨pB,p0,iPath⟩ := arm_to_B ti ig wg rise arm
  obtain ⟨pB',p0',jPath⟩ := arm_to_B tj jg' wg' rise' arm'
  have eq := b_peak_unique P r part ac bc cc qa qb qc ra sq pB pB' p0 p0'
  subst p'
  exact False.elim (third_split P r third ti tj ij ⟨iPath.1,iPath.2.trans (via_symm jPath).2⟩)

include part ac bc cc qa qb qc ra sq in
/-- An actual fractional saddle has a strictly higher fractional peak,
in either residue. For the first residue, two integer landings would
both be the unique B peak and would connect the separated upper arms. -/
theorem higher_peak_of_fractional_saddle {w : Fin n} (frac : Critical P r (center w)) :
    ∃ x : Fin n, CenterPeak P r x ∧ height P r (center w) < height P r (center x) := by
  rcases frac with ⟨u,third⟩|⟨u,b,t,second⟩
  · exact third_has_higher_peak P r part ac bc cc qa qb qc ra sq third
  · obtain ⟨g,x,_,bg,wg,arm,xPeak⟩ := two_thirds_fractional_end P r
      part ac bc cc qa qb qc ra sq second
    have ug : g ≠ u := fun eq => second.outside (eq ▸ wg)
    have rise := second.fan.2.2 g bg ug
    obtain ⟨_,_,_,qH,wH⟩ := two_thirds_trace P r second
    have high : height P r (center w) < height P r (corner g) := by omega
    exact ⟨x,xPeak,(via_symm (strand_above P r arm high)).1⟩

/-- The two local critical sites in a mixed source use the full saddle
budget, so no second fractional saddle can occur. -/
theorem mixed_fractional_saddle_unique (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∀ v : Fin n, Critical P r (center v) → v = w := by
  classical
  intro v cv
  by_contra different
  have budget := saddle_counts P r sq
  have intPos : 1 ≤ (Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)).card :=
    Finset.card_pos.mpr ⟨s,by simp [saddle]⟩
  have double := Finset.card_le_card (show {v,w} ⊆ Finset.univ.filter
    (fun x : Fin n => Critical P r (center x)) from by
    intro x h
    rw [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp [cv,frac])
  rw [Finset.card_pair different] at double
  omega

include part ac bc cc qa qb qc ra sq in
/-- The mixed branch has exactly one fractional peak and it lies
strictly above the fractional saddle. -/
theorem mixed_fractional_peak_above_saddle {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∃ x : Fin n, CenterPeak P r x ∧ height P r (center w) < height P r (center x) ∧
      ∀ v, CenterPeak P r v → v = x := by
  obtain ⟨x,peak,high⟩ := higher_peak_of_fractional_saddle P r part ac bc cc qa qb qc ra sq frac
  have unique := mixed_fractional_saddle_unique P r sq saddle frac
  exact ⟨x,peak,high,fun _ vp => unique_fractional_peak P r part ac bc cc qa qb qc ra sq unique vp peak⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.higher_peak_of_fractional_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_fractional_saddle_unique
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_fractional_peak_above_saddle
