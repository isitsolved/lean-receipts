import HeZhangSphere.Branch222CommonBands
import HeZhangSphere.Branch222PeakQuota
import HeZhangSphere.Branch330Splice
import HeZhangSphere.Branch330Entrances

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem three_holes {p t : Face G} (rp : r ≠ p) (rt : r ≠ t) (pt : p ≠ t)
    (p0 : arity P r p = 0) (t0 : arity P r t = 0) (none : saddles P r = ∅)
    (cost : (Finset.univ.filter (selected P r)).card + 3 = G.faces.length) (g : Face G) :
    (arity P r g : ℚ) + (if g = r then 1 else 0) + (if g = p then 1 else 0) +
      (if g = t then 1 else 0) = 1 := by
  classical
  let m (g : Face G) := arity P r g + (if g = r then 1 else 0) +
    (if g = p then 1 else 0) + (if g = t then 1 else 0)
  have cap (x : Face G) : m x ≤ 1 := by
    have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
    have ns : x ∉ saddles P r := by simp [none]
    have small : arity P r x ≤ 1 := by
      by_contra! h
      exact ns (Finset.mem_filter.mpr ⟨by simp,h⟩)
    by_cases a : x = r
    · subst x; simp [m,r0,rp,rt]
    by_cases b : x = p
    · subst x; simp [m,p0,a,pt]
    by_cases d : x = t <;> simp_all [m]
  have count : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  have total : ∑ x : Face G, m x = ∑ _x : Face G, 1 := by
    simp only [m,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,←support_card_eq_sum,count]; omega
  have eq := (Finset.sum_eq_sum_iff_of_le (fun x (_ : x ∈ (Finset.univ : Finset (Face G))) => cap x)).mp total g (Finset.mem_univ g)
  change m g = 1 at eq
  unfold m at eq
  split_ifs at * <;> exact_mod_cast eq

theorem anchor_occupancy (f : Fin n → ℚ) (x : Fin n) (g : Face G) :
    occupancyQ P (anchorPotential P f x) g = occupancyQ P f g + if x ∈ g.val then 1 else 0 := by
  classical
  have one (v) : signedValue P (anchorPotential P f x) v = signedValue P f v + if v = x then 1 else 0 := by
    by_cases eq : v = x
    · subst v; cases col : P.part x <;> simp [signedValue,anchorPotential,signed,col]; ring
    · simp [signedValue,anchorPotential,eq]
  unfold occupancyQ
  rw [←List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp g.property)).1,
    ←List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp g.property)).1]
  simp [one,Finset.sum_add_distrib]

theorem initial_support : support P (initial P r) = Finset.univ.filter (selected P r) := by
  ext e
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold initial
  rw [height_load]
  split <;> simp_all

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- At an actual two-thirds stop whose upstairs strands reach integer peaks,
the three vacancy transfers and the central triangle fill give unit occupancy
at every face and the exact target cardinality. -/
theorem two_thirds_from_strands_with_bands {u s : Face G} {b w : Fin n} (h : Branch330.TwoThirds P r u b w s)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {i j p t : Face G} (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val)
    (bj : b ∈ j.val) (wj : w ∈ j.val) (a : Strand P r i (corner p)) (d : Strand P r j (corner t)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      (∀ e : Edge G, atVertex b e → load P f e = 1) ∧ CommonBands P r u i j f := by
  classical
  obtain ⟨c,proper⟩ := face_three_color G
  obtain ⟨cp,p0⟩ := a.endpoint P r c proper
  obtain ⟨ct,t0⟩ := d.endpoint P r c proper
  have iu : i ≠ u := fun e => h.outside (e ▸ wi)
  have ju : j ≠ u := fun e => h.outside (e ▸ wj)
  have ci : c i ≠ c u := fun e => iu (around_distinct G c proper bi h.fan.2.1 e)
  have cj : c j ≠ c u := fun e => ju (around_distinct G c proper bj h.fan.2.1 e)
  have cij : c i ≠ c j := fun e => ij (around_distinct G c proper bi bj e)
  have cr := fan_root_color P r c proper h.fan
  have rp : r ≠ p := fun e => ci (cp.symm.trans ((congrArg c e).symm.trans cr.symm))
  have rt : r ≠ t := fun e => cj (ct.symm.trans ((congrArg c e).symm.trans cr.symm))
  have pt : p ≠ t := fun e => cij (cp.symm.trans ((congrArg c e).trans ct))
  obtain ⟨k,f,rep⟩ := Branch330.root_to_two_thirds P r h
  obtain ⟨F,bin,cost,bottom,lower,occ,H,bands,binH,fixed,upper⟩ := three_transfers_with_bands P r c proper rep
    (h.fan.2.2 i bi iu) (h.fan.2.2 j bj ju) a d cij
  have old := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.2
  have sizes := balanced_sizes part ac bc cc qa qb qc
  have balance := three_holes P r rp rt pt p0 t0 none (old.trans sizes.2.2.symm)
  have filled (g : Face G) : occupancyQ P F g + (if b ∈ g.val then 1 else 0) = 1 := by
    rw [occ,balance g]
    by_cases bg : b ∈ g.val
    · rcases triangle_faces h.fan.2.1 bi bj iu.symm ju.symm ij bg with e|e|e <;>
        subst g <;> simp [h.fan.2.1,bi,bj,iu,ju,ij,Ne.symm iu,Ne.symm ju,Ne.symm ij]
    · have gu : g ≠ u := fun e => bg (e ▸ h.fan.2.1)
      have gi : g ≠ i := fun e => bg (e ▸ bi)
      have gj : g ≠ j := fun e => bg (e ▸ bj)
      simp [gu,gi,gj,bg]
  have empty := zero_star_of_holes P F bin (b := b) (fun g bg => by simpa [bg] using filled g)
  obtain ⟨newBin,nc⟩ := fill_triangle P F bin b empty
  refine ⟨anchorPotential P F b,newBin,?_,fun g => (anchor_occupancy P F b g).trans (filled g),?_,?_⟩
  · rw [nc,cost,initial_support]; exact old
  · intro e be; simp [anchor_load,be,empty e be]
  · let d := height P r (corner u)/6
    have lb : level P r b = d := by
      have hi := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
      have rad := height_of_radius P r h.fan.2.1
      have md := height_mod P r (corner u)
      simp [phase,h.fan.1] at rad md
      unfold d level
      omega
    have rise := h.fan.2.2 i bi iu
    refine ⟨k,f,H,rep,bands,binH,fixed,?_,?_,?_⟩
    · intro v hv
      have ne : v ≠ b := by rintro rfl; omega
      simpa [anchorPotential,ne] using lower v (by omega)
    · intro v hv
      have ne : v ≠ b := by rintro rfl; omega
      simpa [anchorPotential,ne] using upper v hv.le
    · intro v hv
      rw [anchorPotential,bottom v hv,initial,hv]
      by_cases ne : v = b
      · simp [ne,signed,h.fan.1]; linarith
      · simp [ne]

theorem two_thirds_from_strands {u s : Face G} {b w : Fin n} (h : Branch330.TwoThirds P r u b w s)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {i j p t : Face G} (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val)
    (bj : b ∈ j.val) (wj : w ∈ j.val) (a : Strand P r i (corner p)) (d : Strand P r j (corner t)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      ∀ e : Edge G, atVertex b e → load P f e = 1 := by
  obtain ⟨f,bin,cost,unit,full,_⟩ :=
    two_thirds_from_strands_with_bands P r part ac bc cc qa qb qc h ra sq none ij bi wi bj wj a d
  exact ⟨f,bin,cost,unit,full⟩

theorem two_thirds_unit {u s : Face G} {b w : Fin n} (h : Branch330.TwoThirds P r u b w s)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (ends : ∀ v : Fin n, ¬CenterPeak P r v) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      ∀ e : Edge G, atVertex b e → load P f e = 1 := by
  classical
  obtain ⟨i,j,ij,bi,wi,bj,wj,⟨z,ai⟩,⟨y,aj⟩⟩ := Branch330.two_thirds_strands P r h
  obtain ⟨c,proper⟩ := face_three_color G
  have peak {g v} (a : Strand P r g v) : ∃ p, Strand P r g (corner p) ∧ c p = c g ∧ arity P r p = 0 := by
    have v' := a.endpoint P r c proper
    cases v with
    | corner p => exact ⟨p,a,v'⟩
    | center x => exact False.elim (ends x v')
  obtain ⟨p,a,cp,p0⟩ := peak ai
  obtain ⟨t,d,ct,t0⟩ := peak aj
  exact two_thirds_from_strands P r part ac bc cc qa qb qc h ra sq none ij bi wi bj wj a d

theorem single_two_thirds_unit {u s : Face G} {b w : Fin n} (h : Branch330.TwoThirds P r u b w s)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (single : ∀ v : Fin n, Branch330.Critical P r (center v) → v = w) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      (∀ g : Face G, occupancyQ P f g = 1) ∧
      ∀ e : Edge G, atVertex b e → load P f e = 1 :=
  two_thirds_unit P r part ac bc cc qa qb qc h ra sq none
    (no_fractional_peak_of_single_stop P r part ac bc cc qa qb qc ra sq none single)

#print axioms three_holes
#print axioms two_thirds_from_strands_with_bands
#print axioms single_two_thirds_unit
end HeZhang.FacialMap.Sphere.Branch222
