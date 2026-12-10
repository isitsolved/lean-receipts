import HeZhangSphere.Branch600GateCount

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}
variable {A B C : List (List (Fin n))}

theorem BalancedLevel.four (a : Anchored P r p f x y) (sq : r.val.length = 4)
    (h : BalancedLevel P r s f x y k)
    (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    boundaryLength (G := G) (pureShore s (!s r)) = 4 := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have white : W.card = 2 := h.all_white_gates P r a sq six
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

theorem bicolored_four (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    (a : Anchored P r p f x y) (sq : r.val.length = 4)
    (h : BalancedLevel P r s f x y k)
    (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    let S := pureShore s (!s r)
    boundaryLength (G := G) S = 4 ∧
    ∀ e ∈ Seam.gateEdges G S, (left G e).val ∉ A ∧ (right G e).val ∉ A := by
  classical
  let S := pureShore s (!s r)
  let vMass (v : Fin n) := if S v then spin P v else 0
  let val (d : Fin n × Fin n) : ℚ := if P.part d.1 then indicator S d.2-indicator S d.1
    else indicator S d.1-indicator S d.2
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have stay {u v : Fin n} {g : Face G} (ga : g.val ∈ A) (gu : u ∈ g.val) (gv : v ∈ g.val)
      (adj : v ∈ G.neighbors u) (wh : P.part u = true) (inside : S u = true) : S v = true := by
    exact decide_eq_true (h.white_stays P r a sq six c proper (G.symmetric _ _ adj) wh
      (of_decide_eq_true inside) gu gv (by simp [c,classColor,ra,ga]))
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
    rw [show (∑ v : Fin n, vMass v) = -charge P s (!s r) from ?_,h.zero,neg_zero]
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
  refine ⟨h.four P r a sq six,fun e hit => ?_⟩
  have cross := (Seam.gateEdges_iff e).mp hit
  exact ⟨fun ga => cross (allZero ga ((faceOf_eq G (d := e.val)).mp rfl)),
    fun ga => cross (allZero ga ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)).symm⟩

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.bicolored_four
