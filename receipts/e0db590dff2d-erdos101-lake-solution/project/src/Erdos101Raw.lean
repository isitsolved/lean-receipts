import FormalConjecturesForMathlib.Geometry.«2d»
import CapSupply101

/-! Convert actual real points and four-point affine lines to the checked finite cap geometry. -/

namespace Erdos101Adapter

open EuclideanGeometry CapSupply101 CapPlane101 CapRecords101
local notation "Pt" => EuclideanSpace ℝ (Fin 2)
local notation "Ln" => AffineSubspace ℝ Pt

private def axisX (p : Pt) : ℝ := p 0
private def axisY (p : Pt) : ℝ := p 1
private def point2 (a b : ℝ) : Pt := WithLp.toLp 2 (fun i => if i = 0 then a else b)

private theorem coords_inj {p q : Pt} (hx : axisX p = axisX q) (hy : axisY p = axisY q) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

private theorem point2_x (x y : ℝ) : axisX (point2 x y) = x := by rfl
private theorem point2_y (x y : ℝ) : axisY (point2 x y) = y := by rfl

private def fromPair (p q : Pt) (h : p ≠ q) : ParamLine ℝ where
  X := axisX p
  Y := axisY p
  dx := axisX q - axisX p
  dy := axisY q - axisY p
  proper := by
    by_contra! hp
    exact h (coords_inj (sub_eq_zero.mp hp.1).symm (sub_eq_zero.mp hp.2).symm)

private theorem fromPair_mem {p q z : Pt} (h : p ≠ q) :
    (fromPair p q h).atPoint axisX axisY z ↔ z ∈ affineSpan ℝ ({p,q} : Set Pt) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, hx, hy⟩
    refine ⟨t, coords_inj ?_ ?_⟩
    · simpa [fromPair, axisX, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hx.symm
    · simpa [fromPair, axisY, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hy.symm
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_, ?_⟩
    · simp [fromPair, axisX, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · simp [fromPair, axisY, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private theorem lines_finite {S : Set Pt} (hS : S.Finite) :
    (linesWithPointsFor 4 S).Finite := by
  refine ((hS.prod hS).image (fun p : Pt × Pt => affineSpan ℝ ({p.1,p.2} : Set Pt))).subset ?_
  rintro e ⟨⟨p,hp,q,hq,hne,he⟩,_⟩
  exact ⟨(p,q), ⟨hp,hq⟩, he⟩

private theorem exists_parameter {S : Set Pt} {e : Ln} (he : e ∈ linesWithPointsFor 4 S) :
    ∃ L : ParamLine ℝ, ∀ v : Pt, L.atPoint axisX axisY v ↔ v ∈ e := by
  rcases he with ⟨⟨p,hp,q,hq,hne,he⟩,_⟩
  subst e
  exact ⟨fromPair p q hne, fun _ => fromPair_mem hne⟩

noncomputable def parameter (S : Set Pt) (e : Ln) : ParamLine ℝ := by
  classical
  exact if h : e ∈ linesWithPointsFor 4 S then Classical.choose (exists_parameter h)
    else ⟨0,0,1,0,Or.inl one_ne_zero⟩

private theorem parameter_mem {S : Set Pt} {e : Ln} (he : e ∈ linesWithPointsFor 4 S) (v : Pt) :
    (parameter S e).atPoint axisX axisY v ↔ v ∈ e := by
  classical
  rw [parameter, dif_pos he]
  exact Classical.choose_spec (exists_parameter he) v

private theorem cap_from_points {S : Set Pt} (hc : NonCollinearFor 5 S)
    {s : List Pt} (hns : s.Nodup) (hS : ∀ p ∈ s, p ∈ S) {u : List Pt}
    (hs : u.Sublist s) (hu : u.length = 5) : ¬ Parametric axisX axisY u := by
  classical
  let T : Set Pt := (↑u.toFinset : Set Pt)
  have hn : T.ncard = 5 := by
    change (↑u.toFinset : Set Pt).ncard = 5
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (hns.sublist hs), hu]
  intro hParam
  apply hc T (fun p hp => hS p (hs.subset (List.mem_toFinset.mp hp))) (Finset.finite_toSet _) hn
  rcases hParam with ⟨x,y,a,b,h⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨point2 x y, point2 a b, ?_⟩
  intro p hp
  rcases h p (List.mem_toFinset.mp hp) with ⟨t,hx,hy⟩
  refine ⟨t,coords_inj ?_ ?_⟩
  · have hz : axisX (t • point2 a b +ᵥ point2 x y) = t*a+x := by
      change axisX (t • point2 a b + point2 x y) = _
      simp [axisX, point2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact hx.trans hz.symm
  · have hz : axisY (t • point2 a b +ᵥ point2 x y) = t*b+y := by
      change axisY (t • point2 a b + point2 x y) = _
      simp [axisY, point2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact hy.trans hz.symm

theorem originalOfSet (S : Set Pt) (hS : S.Finite) (hc : NonCollinearFor 5 S) :
    ∃ o : Original Pt Ln ℝ, o.s.length = S.ncard ∧
      o.lines.length = (linesWithPointsFor 4 S).ncard := by
  classical
  let T := linesWithPointsFor 4 S
  let hT : T.Finite := lines_finite hS
  let s := hS.toFinset.toList
  let lines := hT.toFinset.toList
  have hm (p : Pt) : p ∈ s ↔ p ∈ S := by simp [s]
  have hl (e : Ln) : e ∈ lines ↔ e ∈ T := by simp [lines]
  have hr : Raw s lines (parameter S) axisX axisY := by
    refine ⟨Finset.nodup_toList _,?_,?_,Finset.nodup_toList _,?_,?_⟩
    · intro p hp q hq hx hy
      exact coords_inj hx hy
    · intro u hs hu
      exact cap_from_points hc (Finset.nodup_toList _) (fun p h => (hm p).mp h) hs hu
    · intro e he f hf hh
      ext p
      have he' := parameter_mem ((hl e).mp he) p
      have hf' := parameter_mem ((hl f).mp hf) p
      exact he'.symm.trans ((hh (axisX p) (axisY p)).trans hf')
    · intro e he
      have hmem := (hl e).mp he
      have hi : Set.ncard (↑e ∩ S) = 4 := hmem.2
      let a := lineHits s axisX axisY (parameter S e)
      have ha : a.Nodup := (Finset.nodup_toList hS.toFinset).filter _
      have hEq : (↑a.toFinset : Set Pt) = ↑e ∩ S := by
        ext p
        change p ∈ a.toFinset ↔ p ∈ e ∧ p ∈ S
        simp [a, lineHits, hm, parameter_mem hmem, and_comm]
      change a.length = 4
      rw [← List.toFinset_card_of_nodup ha, ← Set.ncard_coe_finset, hEq, hi]
  refine ⟨⟨s,lines,parameter S,axisX,axisY,hr⟩, ?_, ?_⟩
  · simp [s, Set.ncard_eq_toFinset_card S hS]
  · simp [lines, T, Set.ncard_eq_toFinset_card T hT]

end Erdos101Adapter
