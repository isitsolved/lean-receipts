import HeZhangSphere.Branch222Integer
import HeZhangSphere.Branch222ThreeCut
import HeZhangSphere.Branch411Below
import HeZhangSphere.Branch411Bottom

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem unit_high_faces {k t f} (rep : Branch411.Repaired P r k t f)
    (unit : ∀ g, occupancyQ P f g = 1) {s : Face G → Bool} {j : ℕ}
    (cut : Branch411.MissedLevel (G := G) f j s) (g : Face G) :
    s g = !s r ↔ ∃ v ∈ g.val, Branch411.repairedHigh r f s (j+1) v = true := by
  classical
  let mask (v : Fin n) : ℕ := if f v = (j : ℚ)+1 then 1 else 0
  have bd : BoundaryAt s mask 1 := fun d diff => by simp [mask,(cut d diff).1,(cut d diff).2]
  constructor
  · intro sg
    have ge (v) (vg : v ∈ g.val) : (j : ℚ)+1 ≤ f v := by
      by_contra! lt
      have h := (rep.low_shore P r j s cut v lt g vg).symm.trans sg
      cases e : s r <;> simp [e] at h
    by_contra! no
    have flat (v) (vg : v ∈ g.val) : f v = (j : ℚ)+1 := by
      refine le_antisymm (le_of_not_gt (fun hi => ?_)) (ge v vg)
      have strict := strict_off_level bd (show mask v ≠ 1 by simp [mask,hi.ne']) vg
      have yes : Branch411.repairedHigh r f s (j+1) v = true := decide_eq_true ⟨by simpa using hi,sg ▸ strict⟩
      have bad := no v vg
      simp [yes] at bad
    have z := flat_occupancy P g f _ flat
    rw [unit] at z; norm_num at z
  · rintro ⟨v,vg,yes⟩; exact (of_decide_eq_true yes).2 g vg

theorem high_shores {s : Face G → Bool} {R : Fin n → Bool} (sq : r.val.length = 4)
    (hi : ∃ g, s g = true) (lo : ∃ g, s g = false) (zero : charge P s (!s r) = 0)
    (faces : ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) :
    largeShore R ∧ largeShore (fun v => !R v) ∧ 3 ≤ boundaryLength (G := G) R := by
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
  refine ⟨?_,⟨y,z,by simp [yl],by simp [zl],yz⟩,at_least_three_crossings R ⟨v,yes⟩ ⟨y,yl⟩⟩
  by_contra miss
  have single (w) (rw' : R w = true) : w = v := Classical.byContradiction (fun ne => miss ⟨w,v,rw',yes,ne⟩)
  have facial (g : Face G) : s g = !s r ↔ v ∈ g.val := by
    rw [faces]; exact ⟨fun ⟨w,wg,hit⟩ => single w hit ▸ wg,fun vg => ⟨v,vg,yes⟩⟩
  have ch := Branch330.facial_shore_charge (P := P) v s (!s r) facial
  rw [zero] at ch; cases b : P.part v <;> simp [b] at ch

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- After either incoming repair, the only outstanding double-saddle
obstruction lies strictly below the saddle, strictly above level zero,
and has at most nine edges on its original high boundary. -/
theorem double_cut_below (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t : Face G} {x y : Fin n} (saddle : 2 ≤ arity P r t) (a : LowWedge P r t x)
    (d : LowWedge P r t y) (xy : x ≠ y) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (s : Face G → Bool) (j : ℕ) (k : ℕ) (f : Fin n → ℚ), Branch411.Repaired P r k t f ∧
        Branch411.MissedLevel (G := G) f j s ∧ 6*(j+1) < height P r (corner t) ∧
        3 < boundaryLength (G := G) (Branch411.repairedHigh r f s (j+1)) ∧
        boundaryLength (G := G) (highShore P r s (j+1)) ≤ 9 ∧ ∀ b, charge P s b = 0 := by
  classical
  obtain ⟨k,f,rep,bin,cost,occ⟩ := double_wedge_downward P r part ac bc cc qa qb qc ra sq saddle a d xy x a
  by_cases done : forcing G (primalEdges G (support P f))
  · let U := support P f
    refine Or.inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [U,primalEdges] using cost,?_,done⟩
    intro e he; obtain ⟨v,_,rfl⟩ := List.mem_map.mp he; exact ⟨v.property,adjacent G v.val⟩
  have nn (e) : 0 ≤ load P f e := by rcases bin e with z|z <;> rw [z] <;> decide
  obtain ⟨s,H,yes,no,_,_,bd,zero⟩ := level_bond_of_not_forcing P f nn done
  obtain ⟨e,diff⟩ : ∃ e, s (left G e) ≠ s (right G e) := by
    by_contra! same
    obtain ⟨i,si⟩ := yes; obtain ⟨j,sj⟩ := no
    have eq := dual_connected G s same i j; simp [si,sj] at eq
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, H = (h : ℚ) := by
    have src := (bd e diff).1
    rcases rep.range P r (Sphere.src G e) with z|z
    · exact ⟨_,src.symm.trans z⟩
    · exact ⟨level P r (Sphere.src G e)+1,by rw [←src,z]; simp [Branch411.initial]⟩
  cases h with
  | zero =>
    have kp : k ≠ 0 := by
      rintro rfl
      cases rep with
      | root => simp [arity,lows,below,root_height] at saddle
    exact False.elim (rep.no_zero_cut P r (by omega) sq s yes no (by simpa using bd))
  | succ j =>
    have cut : Branch411.MissedLevel (G := G) f j s := by simpa [Branch411.MissedLevel] using bd
    let R := Branch411.repairedHigh r f s (j+1)
    obtain ⟨big,other,lb⟩ := high_shores P r sq yes no (zero _) (unit_high_faces P r rep occ cut)
    change 3 ≤ boundaryLength (G := G) R at lb
    by_cases three : boundaryLength (G := G) R = 3
    · exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R three big other)
    have above : 6*(j+1) < height P r (corner t) := by
      by_contra! tooHigh
      have ub := rep.double_upper_width P r sq saddle a d xy j s tooHigh cut (zero _)
      rw [←rep.high_agrees P r s _ tooHigh] at ub
      change boundaryLength (G := G) R ≤ 3 at ub; omega
    exact Or.inr ⟨s,j,k,f,rep,cut,above,(lt_of_le_of_ne lb (Ne.symm three)),rep.width_nine P r j s sq cut (zero _),zero⟩

theorem first_band_double_saddle (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t : Face G} {x y : Fin n} (saddle : 2 ≤ arity P r t) (a : LowWedge P r t x)
    (d : LowWedge P r t y) (xy : x ≠ y) (firstBand : height P r (corner t) ≤ 6) :
    cfSize G (2*A.length+B.length) := by
  rcases double_cut_below P r part ac bc cc qa qb qc ra sq saddle a d xy with done|⟨_,j,_,_,_,_,h,_⟩
  · exact done
  · omega

#print axioms first_band_double_saddle
#print axioms double_cut_below
end HeZhang.FacialMap.Sphere.Branch222
