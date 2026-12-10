import HeZhangSphere.Branch411Four
import HeZhangSphere.FourRim
import HeZhangSphere.Branch600Bicolored

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- The short pure-shore boundary is entirely on B-C edges, even before
assuming a particular count of saddles. The white gate gives its root
color, and the actual cover and balance force both senses of every A rim. -/
theorem pure_avoids_root_color (ra : r.val ∈ A) {s k} (cut : BoundaryAt s (level P r) k)
    (balance : charge P s (!s r) = 0) : Disk.avoidsClass (G := G) (pureShore s (!s r)) A := by
  classical
  let S := pureShore s (!s r)
  let vMass (v : Fin n) := if S v then spin P v else 0
  let val (d : Fin n × Fin n) : ℚ := if P.part d.1 then indicator S d.2-indicator S d.1
    else indicator S d.1-indicator S d.2
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have stay {u v : Fin n} {g : Face G} (ga : g.val ∈ A) (gu : u ∈ g.val) (gv : v ∈ g.val)
      (adj : v ∈ G.neighbors u) (wh : P.part u = true) (inside : S u = true) : S v = true := by
    cases out : S v
    · obtain ⟨base,q,arm,uq⟩ := white_gate_arm P r cut (G.symmetric _ _ adj) wh (of_decide_eq_true inside)
        (fun pur => by have yes : S v = true := decide_eq_true pur; simp [yes] at out)
      have fan := arm.fan P r
      have col := fan_root_color P r c proper fan
      have eq : c g = c r := by simp [c,classColor,ra,ga]
      have same := around_distinct G c proper gv fan.2.1 (eq.trans col.symm)
      exact False.elim (uq (same ▸ gu))
    · rfl
  have nn {g : Face G} (ga : g.val ∈ A) {d : Fin n × Fin n} (dg : d ∈ darts g.val) : 0 ≤ val d := by
    have adj := dart_iff.mpr ⟨g.val,List.mem_toFinset.mp g.property,dg⟩
    have ends := dart_ends dg
    have co := P.cross _ _ adj
    cases b : P.part d.1 <;> cases u : S d.1 <;> cases v : S d.2 <;> try simp [val,indicator,b,u,v]
    · have eq := stay ga ends.2 ends.1 (G.symmetric _ _ adj) (by simp [co,b]) v
      simp [u] at eq
    · have eq := stay ga ends.1 ends.2 adj b u
      simp [v] at eq
  have nd (g : Face G) := (List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp g.property)
  have bd (g : Face G) : (∑ d ∈ (darts g.val).toFinset, val d) = 2*(faceMass P S g.val : ℚ) := by
    rw [List.sum_toFinset _ (nd g),mass_cast]; exact Branch222.boundary_occupancy P _ g
  have faceNN (l : List (Fin n)) (la : l ∈ A) : 0 ≤ faceMass P S l := by
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
    have sum := Finset.sum_nonneg (s := (darts g.val).toFinset) (fun d m => nn (g := g) la (List.mem_toFinset.mp m))
    rw [bd] at sum
    exact_mod_cast (show (0 : ℚ) ≤ faceMass P S g.val by linarith)
  have sum : (A.map (faceMass P S)).sum = 0 := by
    have group (ls : List (List (Fin n))) : (ls.map (faceMass P S)).sum = (ls.flatten.map vMass).sum := by
      induction ls with
      | nil => rfl
      | cons l ls ih => simp [faceMass,vMass] at ih ⊢; exact ih
    rw [group,(ac.map vMass).sum_eq,←List.sum_toFinset _ (List.nodup_finRange n)]
    rw [show (List.finRange n).toFinset = Finset.univ from by ext; simp]
    rw [show (∑ v : Fin n, vMass v) = -charge P s (!s r) from ?_,balance,neg_zero]
    unfold charge; rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _; by_cases m : Strict s (!s r) v <;> cases co : P.part v <;> simp [vMass,S,pureShore,m,spin,co]
  have allZero {g : Face G} (ga : g.val ∈ A) {d : Fin n × Fin n} (dg : d ∈ darts g.val) : S d.1 = S d.2 := by
    have ndA := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
    rw [←List.sum_toFinset _ ndA] at sum
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun l m => faceNN l (List.mem_toFinset.mp m))).mp sum _ (List.mem_toFinset.mpr ga)
    have eq := bd g
    rw [zero] at eq
    have z : (∑ i ∈ (darts g.val).toFinset, val i) = 0 := by simpa using eq
    have dz := (Finset.sum_eq_zero_iff_of_nonneg (fun i m => nn ga (List.mem_toFinset.mp m))).mp z _ (List.mem_toFinset.mpr dg)
    cases co : P.part d.1 <;> cases i : S d.1 <;> cases j : S d.2 <;> simp [val,indicator,co,i,j] at dz ⊢
  intro e hit
  have cross := (Seam.gateEdges_iff e).mp hit
  exact ⟨fun ga => cross (allZero ga ((faceOf_eq G (d := e.val)).mp rfl)),
    fun ga => cross (allZero ga ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)).symm⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.pure_avoids_root_color
