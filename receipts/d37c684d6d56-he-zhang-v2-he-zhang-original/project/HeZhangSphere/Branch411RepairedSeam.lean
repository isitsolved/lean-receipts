import HeZhangSphere.Branch222DownwardGates
import HeZhangSphere.Branch600NineApplications
import HeZhangSphere.Branch411Construction

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem occupancy_mono_from_edges {f g : Fin n → ℚ}
    (le : ∀ e, load P f e ≤ load P g e) (q : Face G) : occupancyQ P f q ≤ occupancyQ P g q := by
  let value (h : Fin n → ℚ) (d : Fin n × Fin n) :=
    if P.part d.1 then h d.2-h d.1 else h d.1-h d.2
  have formula (h : Fin n → ℚ) (d : Dart G) : value h d.val = load P h (undirected d) := by
    have c := P.cross _ _ (adjacent G d)
    unfold value load src dst
    simp only [edge_pair]
    unfold edge
    by_cases xy : d.val.1 ≤ d.val.2 <;> cases b : P.part d.val.1 <;> simp [xy,b,c]
  have bound (l : List (Fin n × Fin n)) (sub : ∀ d ∈ l, d ∈ darts q.val) :
      (l.map (value f)).sum ≤ (l.map (value g)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      let d : Dart G := ⟨a,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q.val,List.mem_toFinset.mp q.property,sub a (by simp)⟩)⟩
      have w := le (undirected d)
      rw [←formula f,←formula g] at w
      exact add_le_add w (ih (fun v hv => sub v (by simp [hv])))
  have h := bound (darts q.val) (fun _ => id)
  change boundaryLoad P f q ≤ boundaryLoad P g q at h
  rw [Branch222.boundary_occupancy,Branch222.boundary_occupancy] at h
  linarith

/-- At a missed integer level, the high shore is charged against the
available face occupancy. A face of occupancy at most one cannot contain
the entire high shore if its perimeter is at least six. -/
theorem Repaired.high_not_contained {k t f} (rep : Repaired P r k t f)
    {s : Face G → Bool} {h : ℕ} (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ))
    (large : 6 ≤ boundaryLength (G := G) (repairedHigh r f s h)) {q : Face G}
    (unit : occupancyQ P f q ≤ 1) (inside : ∀ v, repairedHigh r f s h v = true → v ∈ q.val) : False := by
  classical
  let R := repairedHigh r f s h
  let mask (x : Fin n) := if f x = (h : ℚ) then (1 : ℕ) else 0
  have flat : BoundaryAt s mask 1 := fun e d => by simp [mask,(cut e d).1,(cut e d).2]
  have nonneg (e) : 0 ≤ load P f e := by
    rcases (rep.invariants P r).2.2 e with z|z <;> simp [z]
  have gates := Disk.rational_high_gate P f (h : ℚ) s (!s r) nonneg cut R (fun v => by simp [R,repairedHigh])
  have lower {u v} (adj : v ∈ G.neighbors u) (high : R u = true) (off : R v = false) :
      P.part u = false ∧ P.part v = true ∧ (1 : ℚ) ≤ f u - f v := by
    have col : P.part u = false := gates (dartOf G adj) (mem_crossings.mpr ⟨high,off⟩)
    have cu := (of_decide_eq_true high).1
    have le : f v ≤ (h : ℚ) := by
      apply le_of_not_gt
      intro gt
      obtain ⟨g,_,_,ug,vg,_⟩ := edge_faces adj
      have same := (of_decide_eq_true high).2 g ug
      have yes : R v = true := decide_eq_true ⟨gt,same ▸ strict_off_level flat (by simp [mask,gt.ne']) (f := g) vg⟩
      simp [yes] at off
    have top : (h : ℚ)+1 ≤ f u := by
      rw [←rep.cast_level P r u] at cu ⊢
      exact_mod_cast (show h+1 ≤ repairedLevel P r f u by
        have : h < repairedLevel P r f u := by exact_mod_cast cu
        omega)
    refine ⟨col,by simp [P.cross _ _ adj,col],by linarith⟩
  have dominated (e : Edge G) : load P (indicator R) e ≤ load P f e := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases a : R (src G e) <;> cases b : R (dst G e)
    · simpa [load,indicator,a,b] using nonneg e
    · obtain ⟨_,white,atLeast⟩ := lower (G.symmetric _ _ adj) b a
      simpa [load,indicator,a,b,white] using atLeast
    · obtain ⟨black,_,atLeast⟩ := lower adj a b
      simpa [load,indicator,a,b,black] using atLeast
    · simpa [load,indicator,a,b] using nonneg e
  have mass := three_times_mass P R
  conv_rhs at mass => rw [←Finset.sum_filter]
  change (3*(∑ x : Fin n, if R x then spin P x else 0) : ℤ) =
    ∑ d ∈ crossings (G := G) R, spin P d.val.1 at mass
  have allBlack (d : Dart G) (hd : d ∈ crossings (G := G) R) : spin P d.val.1 = (1 : ℤ) := by
    simp [spin,gates d hd]
  have sumGate := Finset.sum_congr rfl allBlack
  rw [sumGate] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change _ = (boundaryLength (G := G) R : ℤ) at mass
  have faceSum : (∑ x : Fin n, if R x then spin P x else 0) = faceMass P R q.val := by
    unfold faceMass
    rw [←List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp q.property)).1]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ vm
    cases hv : R v
    · rfl
    · exact False.elim (vm (List.mem_toFinset.mpr (inside v hv)))
  rw [faceSum] at mass
  change 6 ≤ boundaryLength (G := G) R at large
  have two : (2 : ℤ) ≤ faceMass P R q.val := by omega
  have le := occupancy_mono_from_edges P dominated q
  rw [←mass_cast] at le
  have twoQ : (2 : ℚ) ≤ (faceMass P R q.val : ℚ) := by exact_mod_cast two
  linarith

private theorem repaired_white_root_zero {k t f} (rep : Repaired P r k t f) {v : Fin n}
    (vr : v ∈ r.val) (white : P.part v = true) : f v = 0 := by
  have rad := height_of_radius P r vr
  have lv : level P r v = 0 := by
    simp [phase,white,root_height] at rad
    unfold level
    omega
  have init : Branch411.initial P r v = 0 := by simp [Branch411.initial,lv]
  rcases rep.band P r 0 with none|⟨p,q,u,z,fan,arr,lu,lz,changed⟩
  · exact (none v lv).trans init
  have up := (arrival_levels P r fan arr).1
  have pmod := height_mod P r (corner p)
  simp only [phase] at pmod
  have pr : p = r := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,_,lt⟩ := lower_incident_center P r ne
    omega
  have vu : v ≠ u := fun eq => by simp [eq,fan.1] at white
  have vz : v ≠ z := fun eq => arr.leftOld (pr ▸ (eq ▸ vr))
  simpa [vu,vz,init] using changed v lv

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

set_option maxHeartbeats 1000000 in
theorem repaired_cut_has_exception (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {k t f} (rep : Repaired P r k t f)
    (unit : ∀ g, occupancyQ P f g ≤ 1) {s j} (cut : MissedLevel (G := G) f j s)
    (zero : charge P s (!s r) = 0)
    (large : 6 ≤ boundaryLength (G := G) (repairedHigh r f s (j+1))) :
    ∃ g : Face G, height P r (corner g) ≤ 6*(j+1) ∧ s g = !s r := by
  classical
  apply Classical.byContradiction
  intro no
  have low (g : Face G) (lg : height P r (corner g) ≤ 6*(j+1)) : s g = s r := by
    have h : s g ≠ !s r := fun h => no ⟨g,lg,h⟩
    cases b : s r <;> cases d : s g <;> simp_all
  let R := repairedHigh r f s (j+1)
  let S := pureShore s (!s r)
  have live : ∃ v, R v = true := by
    apply Classical.byContradiction
    intro none
    have all (v) : R v = false := by cases h : R v <;> first | rfl | exact False.elim (none ⟨v,h⟩)
    have eq : boundaryLength (G := G) R = 0 := by simp [boundaryLength,all]
    change 6 ≤ boundaryLength (G := G) R at large
    omega
  obtain ⟨v,rv⟩ := live
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have off : S x = false := by
    apply decide_eq_false
    intro yes
    have eq := yes r xr
    cases b : s r <;> simp [b] at eq
  have inS : S v = true := decide_eq_true (of_decide_eq_true rv).2
  have min := at_least_three_crossings (G := G) S ⟨v,inS⟩ ⟨x,off⟩
  obtain ⟨max,d,parity⟩ := Branch222.repaired_pure_parity P r rep sq cut low zero
  change boundaryLength (G := G) S ≤ 4 at max
  change boundaryLength (G := G) S = d+d at parity
  have four : boundaryLength (G := G) S = 4 := by omega
  have avoid := Branch222.repaired_pure_avoids P r part ac bc cc rep ra cut low zero
  obtain ⟨q,_,sqQ,shape⟩ := Disk.square_cap_of_bicolored_four part ac bc cc separate S four avoid
  rcases shape with inSide|outSide
  · have contained (u) (ru : R u = true) : u ∈ q.val := List.mem_toFinset.mp (inSide ▸
      (show u ∈ Seam.vertices S from Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (of_decide_eq_true ru).2⟩))
    have flat (e : Edge G) (diff : s (left G e) ≠ s (right G e)) :
        f (src G e) = ((j+1 : ℕ) : ℚ) ∧ f (dst G e) = ((j+1 : ℕ) : ℚ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using cut e diff
    exact rep.high_not_contained P r flat large (unit q) contained
  · have whites := face_whites P r
    obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
    obtain ⟨wr,white⟩ := List.mem_filter.mp mem
    have lo : f w < (j : ℚ)+1 := by rw [repaired_white_root_zero P r rep wr white]; positivity
    have room := root_anchor_outside P r sq wr white (rep.low_shore P r j s cut w lo)
    change 4 < (Seam.vertices (fun v => !S v)).card at room
    rw [outSide,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,sqQ] at room
    omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.high_not_contained
#print axioms HeZhang.FacialMap.Sphere.Branch411.repaired_cut_has_exception
