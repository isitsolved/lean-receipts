import HeZhangSphere.Branch411Width
import HeZhangSphere.Branch411Nine

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem arm_floor {base k p u} (a : Arm P r base k p u) :
    height P r (corner p) = 6*k := by
  induction a with
  | start => simp [root_height]
  | step _ step _ ih => have := step.unitRise; omega

private theorem terminal_step {p q t : Face G} {u z b} (fan : Fan P r p u)
    (arrival : Arrival P r p u q z) (step : Follows P r p u t b) : q = t := by
  obtain ⟨w,wt,uw,wp,ut,_⟩ := step.witness
  obtain rfl := next_white_unique fan.2.1 arrival.across uw arrival.leftOld wp
  obtain ⟨s,g,sg,us,zs,ug,zg⟩ := edge_faces arrival.across
  rcases triangle_faces arrival.wedge.1 zs zg (fun e => arrival.leftNew (e ▸ us))
      (fun e => arrival.leftNew (e ▸ ug)) sg wt with e|e|e
  · exact e.symm
  · exact False.elim (ut (e ▸ us))
  · exact False.elim (ut (e ▸ ug))

private theorem arm_cannot_pass {base q z} (stop : ArmEnds P r base q z)
    {k g b} (a : Arm P r base k g b) : height P r (corner g) < height P r (corner q) := by
  obtain ⟨j,p,u,previous,arrival,dead⟩ := stop
  have prior := arm_floor P r previous
  have rise := arrival.unitRise
  have limit : k ≤ j := by
    induction a with
    | start => omega
    | @step h t v l w arm step fan ih =>
      by_contra! gt
      obtain rfl : h = j := by omega
      obtain ⟨rfl,rfl⟩ := arm.deterministic P r previous
      have eq := terminal_step P r (arm.fan P r) arrival step
      exact dead w (eq ▸ fan)
  have ht := arm_floor P r a
  omega

/-- Once both distinct root rays terminate at a saddle, no fan at or
above that saddle can witness an old ear, irrespective of which ray was moved. -/
theorem fans_below_double {q z w} (sq : r.val.length = 4) (saddle : 2 ≤ arity P r q)
    (wa : LowWedge P r q z) (wb : LowWedge P r q w) (ne : z ≠ w)
    {p b} (fan : Fan P r p b) : height P r (corner p) < height P r (corner q) := by
  obtain ⟨a,ar,ab,sa⟩ := saddle_wedge_on_terminal_arm P r saddle wa
  obtain ⟨d,dr,db,sd⟩ := saddle_wedge_on_terminal_arm P r saddle wb
  have ad : a ≠ d := by rintro rfl; exact ne (terminal_unique P r sa sd).2
  obtain ⟨v,k,walk,_⟩ := every_fan_on_arm P r fan
  have origin := walk.base_fan P r
  let bases := r.val.filter (fun x => !P.part x)
  have mem {x} (xr : x ∈ r.val) (black : P.part x = false) : x ∈ bases := by simp [bases,xr,black]
  have total := (List.filter_append_perm P.part r.val).length_eq
  have count := face_whites P r
  simp only [List.length_append] at total
  have len : bases.length = 2 := by unfold bases; omega
  by_cases va : v = a
  · exact arm_cannot_pass P r sa (va ▸ walk)
  by_cases vd : v = d
  · exact arm_cannot_pass P r sd (vd ▸ walk)
  have cap := packing_length [a,d,v] bases (by simp [ad,Ne.symm va,Ne.symm vd])
    (by simp [mem ar ab,mem dr db,mem origin.2.1 origin.1])
  simp [len] at cap

theorem Repaired.double_upper_width {k t f} (rep : Repaired P r k t f) {q z w}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r q)
    (wa : LowWedge P r q z) (wb : LowWedge P r q w) (ne : z ≠ w)
    (j : ℕ) (s : Face G → Bool) (above : height P r (corner q) ≤ 6*(j+1))
    (cut : MissedLevel (G := G) f j s) (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s (j+1)) ≤ 3 := by
  have empty := Finset.eq_empty_of_forall_not_mem (s := ordinaryEars P r s (j+1)) (fun x hx => by
    obtain ⟨p,b,fan,ph,_⟩ := ordinary_ear_fan P r hx
    have := fans_below_double P r sq saddle wa wb ne fan
    omega)
  have h := rep.width_by_ears P r j s cut zero
  simpa [empty] using h

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.fans_below_double
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.double_upper_width
