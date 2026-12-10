import HeZhangSphere.Branch600Ears

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {x y : Fin n} {s : Face G → Bool} {k : Nat}

noncomputable def pureShore (s : Face G → Bool) (b : Bool) (v : Fin n) : Bool := by
  classical exact decide (Strict s b v)

theorem unshifted_white_gates (a : Anchored P r p (initial P r) x y) (sq : r.val.length = 4)
    (h : BalancedLevel P r s (initial P r) x y k)
    (six : boundaryLength (G := G) (highPart (corrected P r (initial P r)) s (!s r) k) = 6) :
    let S := pureShore s (!s r)
    let gates := (crossings (G := G) S).filter (fun d => P.part d.val.1)
    gates.card = 2 ∧ ∀ d ∈ gates, ∃ q, Fan P r q d.val.2 ∧ d.val.1 ∉ q.val := by
  classical
  let R := highPart (corrected P r (initial P r)) s (!s r) k
  let S := pureShore s (!s r)
  let gates := (crossings (G := G) S).filter (fun d => P.part d.val.1)
  let W := plateau P r (initial P r) s k true
  have inc {v} (vR : R v = true) : S v = true := decide_eq_true (of_decide_eq_true vR).2
  have black {v} (co : P.part v = false) (out : R v = false) : S v = false := by
    cases aS : S v
    · rfl
    · have pure : Strict s (!s r) v := of_decide_eq_true aS
      by_cases lt : corrected P r (initial P r) v < k
      · obtain ⟨L⟩ := link_exists (G := G) v
        have eq := (a.layers.low_incident_root P r h.cut lt (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
        cases t : s r <;> simp [t] at eq
      have le : corrected P r (initial P r) v ≤ k := le_of_not_gt (fun gt => by
        have t : R v = true := decide_eq_true ⟨gt,pure⟩; simp [out] at t)
      have mem : v ∈ plateau P r (initial P r) s k false := Finset.mem_filter.mpr ⟨by simp,co,by omega,pure⟩
      simp [(unshifted_plateau P r a h six).1] at mem
  have srcW {d : Dart G} (m : d ∈ gates) : d.val.1 ∈ W := by
    obtain ⟨mm,white⟩ := Finset.mem_filter.mp m
    obtain ⟨ds,dt⟩ := mem_crossings.mp mm
    have pure : Strict s (!s r) d.val.1 := of_decide_eq_true ds
    have out : R d.val.2 = false := Bool.eq_false_iff.mpr (fun t => by have := inc t; simp_all)
    have le : corrected P r (initial P r) d.val.1 ≤ k := by
      apply le_of_not_gt
      intro gt
      have t : R d.val.1 = true := decide_eq_true ⟨gt,pure⟩
      have b := (h.gate_order P r a (adjacent G d) t out).1
      simp_all
    have ge : k ≤ corrected P r (initial P r) d.val.1 := by
      by_contra! low
      obtain ⟨g,_,_,dg,_⟩ := edge_faces (adjacent G d)
      have j := (a.layers.low_incident_root P r h.cut low g dg).symm.trans (pure g dg)
      cases t : s r <;> simp [t] at j
    exact Finset.mem_filter.mpr ⟨by simp,white,le_antisymm le ge,pure⟩
  have dstOut {d : Dart G} (m : d ∈ gates) : R d.val.2 = false := by
    have dt := (mem_crossings.mp (Finset.mem_filter.mp m).1).2
    exact Bool.eq_false_iff.mpr (fun t => by have := inc t; simp_all)
  let index (d : ↥gates) : ↥W := ⟨d.val.val.1,srcW d.property⟩
  have bij : Function.Bijective index := by
    constructor
    · intro d t eq
      have du : d.val.val.1 = t.val.val.1 := congrArg Subtype.val eq
      obtain ⟨b,_,uniq⟩ := unshifted_ear P r a sq h six (srcW d.property)
      have dt := uniq d.val.val.2 ⟨G.symmetric _ _ (adjacent G d.val),dstOut d.property⟩
      have tt := uniq t.val.val.2 ⟨du ▸ G.symmetric _ _ (adjacent G t.val),dstOut t.property⟩
      exact Subtype.ext (Subtype.ext (Prod.ext du (dt.trans tt.symm)))
    · intro w
      obtain ⟨b,⟨adj,out⟩,_⟩ := unshifted_ear P r a sq h six w.property
      obtain ⟨co,_,pure⟩ := (Finset.mem_filter.mp w.property).2
      have db := G.symmetric _ _ adj
      have bc : P.part b = false := by simp [P.cross _ _ db,co]
      let d := dartOf G db
      have md : d ∈ gates := Finset.mem_filter.mpr ⟨mem_crossings.mpr ⟨decide_eq_true pure,black bc out⟩,co⟩
      exact ⟨⟨d,md⟩,rfl⟩
  have cnt := Fintype.card_congr (Equiv.ofBijective index bij)
  simp only [Fintype.card_coe] at cnt
  refine ⟨cnt.trans (unshifted_plateau P r a h six).2,?_⟩
  intro d md
  obtain ⟨_,q,arm,out⟩ := arm_at_neighbour P r a h (srcW md) (G.symmetric _ _ (adjacent G d)) (dstOut md)
  exact ⟨q,arm.fan P r,out⟩

theorem unshifted_four (a : Anchored P r p (initial P r) x y) (sq : r.val.length = 4)
    (h : BalancedLevel P r s (initial P r) x y k)
    (six : boundaryLength (G := G) (highPart (corrected P r (initial P r)) s (!s r) k) = 6) :
    boundaryLength (G := G) (pureShore s (!s r)) = 4 := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have white : W.card = 2 := (unshifted_white_gates P r a sq h six).1
  have mass := three_times_mass P S
  have zero : (∑ v : Fin n, if S v then spin P v else 0) = 0 := by
    rw [show (∑ v : Fin n, if S v then spin P v else 0) = -charge P s (!s r) from ?_,h.zero,neg_zero]
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _; by_cases m : Strict s (!s r) v <;> cases c : P.part v <;> simp [S,pureShore,m,spin,c]
  rw [zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have val (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases c : P.part d.val.1 <;> simp [spin,c]
  simp_rw [val] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  change boundaryLength (G := G) S = 4
  change D.card = 4
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  omega

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.unshifted_four
