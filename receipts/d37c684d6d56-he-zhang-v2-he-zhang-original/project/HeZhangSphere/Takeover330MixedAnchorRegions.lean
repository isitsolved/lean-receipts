import HeZhangSphere.Takeover330MixedAnchorPlateau

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private inward_nat_mono from HeZhangSphere.Branch330FractionalBondsUpper

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two high sides of the actual fractional saddle cannot
communicate in the original geometry above its centroid. -/
theorem black_anchor_regions_separate
    {u t c g : Face G} {x w : Fin n} (two : TwoThirds P r u x w t)
    (gc : g ≠ c) (xc : x ∈ c.val) (xg : x ∈ g.val) (wc : w ∈ c.val) (wg : w ∈ g.val) :
    ¬Via (fun s => height P r (center w) < height P r s) (corner c) (corner g) := by
  have sep := two_thirds_split P r two
  dsimp only at sep
  rcases two_thirds_sides P r two gc.symm xc wc xg wg with ⟨l,r'⟩|⟨l,r'⟩
  · rwa [l,r'] at sep
  · rw [l,r'] at sep
    exact fun path => sep (via_symm path)

/-- A small projected high shore hitting both strict upper sides
cannot contain two distinct vertices in either side. -/
theorem black_anchor_regions_no_upper_pair
    {u t c g : Face G} {x w : Fin n} (two : TwoThirds P r u x w t)
    (gc : g ≠ c) (xc : x ∈ c.val) (xg : x ∈ g.val) (wc : w ∈ c.val) (wg : w ∈ g.val)
    {S : Face G → Bool} {p : Fin n → ℕ} {H : Fin n → ℚ}
    (cast : ∀ v, (p v : ℚ) = H v) (bin : Binary P H)
    (cut : MixedLevelCut H S (level P r x : ℚ))
    (oldHigh : ∀ v, H v ≤ (level P r v : ℚ))
    (noThree : ¬∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun v => !T v))
    (wide : boundaryLength (G := G) (highPart p S (!S r) (level P r x)) ≤ 6)
    (hitC : ∃ v, highPart p S (!S r) (level P r x) v = true ∧
      Via (fun s => height P r (center w) < height P r s) (corner c) (center v))
    (hitG : ∃ v, highPart p S (!S r) (level P r x) v = true ∧
      Via (fun s => height P r (center w) < height P r s) (corner g) (center v)) :
    let R := highPart p S (!S r) (level P r x)
    (3 ≤ boundaryLength (G := G) R ∧ boundaryLength (G := G) R ≠ 3) ∧
    ∀ i j, R i = true → R j = true → i ≠ j →
      ¬Via (fun s => height P r (center w) < height P r s) (center i) (center j) := by
  classical
  let k := level P r x
  let R := highPart p S (!S r) k
  let U (s : Site G) := height P r (center w) < height P r s
  let region (v : Fin n) := decide (Via U (corner c) (center v))
  obtain ⟨i,iR,ci⟩ := hitC
  obtain ⟨j,jR,gj⟩ := hitG
  have banned := black_anchor_regions_separate P r two gc xc xg wc wg
  have iYes : region i = true := decide_eq_true ci
  have jNo : region j = false := decide_eq_false (fun cj =>
    banned ⟨cj.1,cj.2.trans (via_symm gj).2⟩)
  have ij : i ≠ j := fun eq => by rw [eq,jNo] at iYes; contradiction
  have wHeight : height P r (center w) = 6*k+4 := by
    obtain ⟨_,m,_,uh,wh⟩ := two_thirds_trace P r two
    have rad := height_of_radius P r two.fan.2.1
    have hi := fan_black_high P r two.fan x two.fan.2.1 two.fan.1
    simp [phase,two.fan.1] at rad
    unfold k level
    omega
  have above {v : Fin n} (vr : R v = true) : U (center v) := by
    have pHigh : k < p v := (of_decide_eq_true vr).1
    have hHigh : (k : ℚ) < H v := by rw [←cast]; exact_mod_cast pHigh
    have old : k < level P r v := by exact_mod_cast hHigh.trans_le (oldHigh v)
    unfold U
    rw [wHeight]
    unfold level at old
    omega
  have same {a b : Fin n} (p : Via U (center a) (center b)) : region a = region b := by
    apply Bool.eq_iff_iff.mpr
    simp only [region,decide_eq_true_eq]
    exact ⟨fun ca => ⟨ca.1,ca.2.trans p.2⟩,fun cb => ⟨cb.1,cb.2.trans (via_symm p).2⟩⟩
  have edges (a b : Fin n) (ar : R a = true) (br : R b = true) (ab : b ∈ G.neighbors a) :
      region a = region b := same ⟨above ar,.single ⟨.across ab,above ar,above br⟩⟩
  have closed (a b : Fin n) (ar : R a = true) (ab : b ∈ G.neighbors a) (bh : k+1 ≤ p b) :
      R b = true := by
    obtain ⟨g,_,_,ag,bg,_,_⟩ := edge_faces ab
    have high : (k : ℚ) < H b := by rw [←cast]; exact_mod_cast (show k < p b by omega)
    have pure := ((of_decide_eq_true ar).2 g ag) ▸ strict_of_mixed_value cut high.ne' bg
    exact decide_eq_true ⟨show k < p b by omega,pure⟩
  have off {v : Fin n} (vr : v ∈ r.val) : R v = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have bad := (of_decide_eq_true yes).2 r vr
    cases co : S r <;> simp [co] at bad
  have rPos : 0 < r.val.length := by
    have := (G.facial _ (List.mem_toFinset.mp r.property)).2
    omega
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos rPos
  obtain ⟨b,d,bd,ab,ad⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have bOff := off (touch_ends ab).2
  have dOff := off (touch_ends ad).2
  have lo := at_least_three_crossings (G := G) R ⟨i,iR⟩ ⟨a,off ar⟩
  have notThree : boundaryLength (G := G) R ≠ 3 := fun eq => noThree
    ⟨R,eq,⟨i,j,iR,jR,ij⟩,⟨b,d,by simp [bOff],by simp [dOff],bd⟩⟩
  refine ⟨⟨lo,notThree⟩,?_⟩
  intro v q vr qr vq path
  change R v = true at vr
  change R q = true at qr
  change boundaryLength (G := G) R ≤ 6 at wide
  have value := same path
  have order := inward_nat_mono P cast bin
  by_cases trueV : region v = true
  · have trueQ := value.symm.trans trueV
    have bound := high_shore_two_regions_width P p (k+1) order R region
      (fun _ hi => (of_decide_eq_true hi).1) closed edges
      ⟨v,q,by simp [vr,trueV],by simp [qr,trueQ],vq⟩ ⟨j,jR,jNo⟩ ⟨a,off ar⟩ noThree
    omega
  · have falseV : region v = false := Bool.eq_false_iff.mpr trueV
    have falseQ := value.symm.trans falseV
    have bound := high_shore_two_regions_width P p (k+1) order R (fun v => !region v)
      (fun _ hi => (of_decide_eq_true hi).1) closed
      (fun a b ar br ab => congrArg Bool.not (edges a b ar br ab))
      ⟨v,q,by simp [vr,falseV],by simp [qr,falseQ],vq⟩
      ⟨i,iR,by simp [iYes]⟩ ⟨a,off ar⟩ noThree
    omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.black_anchor_regions_no_upper_pair
