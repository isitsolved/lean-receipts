import HeZhangSphere.Branch411High

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem Repaired.high_agrees {k t f} (rep : Repaired P r k t f) (s : Face G → Bool) (h : ℕ)
    (above : height P r (corner t) ≤ 6*h) :
    repairedHigh r f s h = highShore P r s h := by
  funext v
  have iff : (h : ℚ) < f v ↔ h < level P r v := by
    by_cases eq : height P r (corner t)/6 ≤ level P r v
    · rw [(rep.invariants P r).2.1 v eq]; simp [initial]
    · have le : level P r v + 1 ≤ h := by omega
      have lt : ¬ h < level P r v := by omega
      have q : (level P r v : ℚ) + 1 ≤ h := by exact_mod_cast le
      obtain a|a := rep.range P r v <;> simp [a,initial,lt] <;> linarith
  simp [repairedHigh,highShore,highPart,iff]

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem large_high {s : Face G → Bool} {R : Fin n → Bool} (sq : r.val.length = 4)
    (hi : ∃ g, s g = true) (lo : ∃ g, s g = false) (zero : charge P s (!s r) = 0)
    (faces : ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) :
    3 < boundaryLength (G := G) R := by
  obtain ⟨g,sg⟩ : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> assumption
  obtain ⟨v,_,yes⟩ := (faces g).mp sg
  have outside {x} (xr : x ∈ r.val) : R x = false := by
    cases h : R x with
    | false => rfl
    | true =>
      have no := (faces r).mpr ⟨x,xr,h⟩
      cases b : s r <;> simp [b] at no
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨y,z,yz,tx,tz⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  have yl := outside (touch_ends tx).2
  have zl := outside (touch_ends tz).2
  have low : largeShore (fun v => !R v) := ⟨y,z,by simp [yl],by simp [zl],yz⟩
  have high : largeShore R := by
    by_contra miss
    have single (w) (rw' : R w = true) : w = v := Classical.byContradiction (fun ne => miss ⟨w,v,rw',yes,ne⟩)
    have facial (g : Face G) : s g = !s r ↔ v ∈ g.val := by
      rw [faces]; exact ⟨fun ⟨w,wg,hit⟩ => single w hit ▸ wg,fun vg => ⟨v,vg,yes⟩⟩
    have ch := Branch330.facial_shore_charge (P := P) v s (!s r) facial
    rw [zero] at ch
    cases b : P.part v <;> simp [b] at ch
  have lb := at_least_three_crossings (G := G) R ⟨v,yes⟩ ⟨y,yl⟩
  have neq : boundaryLength (G := G) R ≠ 3 := fun e => three_boundary_small part ac bc cc qa qb qc R e ⟨high,low⟩
  omega

/-- At a double terminal saddle either downward ray supplies an exactly
budgeted, fully covered candidate. A counterexample for this same candidate
must have a missed level strictly below the terminal corner. -/
theorem double_failure_below (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t z w} (double : 2 ≤ arity P r t) (l : LowWedge P r t z) (l' : LowWedge P r t w) (ne : z ≠ w) :
    ∃ (k : ℕ) (f : Fin n → ℚ) (p : Face G) (x : Fin n), Repaired P r k t f ∧
      p.val ∈ A ∧ p ≠ r ∧ x ∈ p.val ∧
      (∀ g, occupancyQ P f g = if g = p then 0 else 1) ∧
      let U := support P (anchorPotential P f x)
      U.card = 2*A.length+B.length ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (h : ℕ),
        6*h < height P r (corner t) ∧ (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ)) ∧
        (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s h v = true) ∧
        3 < boundaryLength (G := G) (repairedHigh r f s h) ∧
        boundaryLength (G := G) (highShore P r s h) ≤ 9 ∧ ∀ b, charge P s b = 0) := by
  obtain ⟨k,f,p,x,ray,pa,pr,pz,xp,black,size,_,e,xe,doubled⟩ :=
    saddle_anchor_data P r part ac bc cc qa qb qc ra sq double l
  have prof := double_profile part ac bc cc qa qb qc P r ra sq double l l' ne ray pa pr pz
  have joint := joint_peak_quota P r part ac bc cc qa qb qc ra sq
  have pos : 0 < (saddles P r).card := Finset.card_pos.mpr
    ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,double⟩⟩
  refine ⟨k,f,p,x,ray,pa,pr,xp,prof,by omega,?_⟩
  intro failure
  obtain ⟨s,hi,yes,no,ct,cf,sealedSupport,cut,small,zero⟩ := ray.anchored_obstruction P r x sq failure
  have faces := ray.high_faces P r prof xp black xe doubled sealedSupport cut
  have lower := large_high P r part ac bc cc qa qb qc sq yes no (zero _) faces
  refine ⟨s,hi,?_,yes,no,ct,cf,sealedSupport,cut,faces,lower,small,zero⟩
  apply lt_of_not_ge
  intro above
  rw [ray.high_agrees P r s hi above] at lower
  cases hi with
  | zero =>
    have ht : height P r (corner t) = 0 := by omega
    have neq : t ≠ r := by rintro rfl; simp [arity,lows,below,root_height] at double
    obtain ⟨v,_,lt⟩ := lower_incident_center P r neq
    omega
  | succ j =>
    have ub := ray.double_upper_width P r sq double l l' ne j s above (by simpa [MissedLevel] using cut) (zero _)
    omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.double_failure_below
