import HeZhangSphere.Branch411DoubleCutPort

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem arm_previous {base h q u} (a : Arm P r base (h+1) q u) :
    ∃ p v z, Arm P r base h p v ∧ Arrival P r p v q z ∧ ¬Touch q.val z u := by
  cases a with
  | step prior step fan =>
    obtain ⟨z,zq,across,old,new,white,low,far⟩ := step.witness
    refine ⟨_,_,z,prior,⟨⟨zq,white,low,?_⟩,across,old,new,step.unitRise⟩,far⟩
    intro v tv
    exact fan_black_high P r fan v (touch_ends tv).2 (by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) tv),white])

private theorem same_continuing_fan {q : Face G} {u v}
    (qr : q ≠ r) (a : Fan P r q u) (b : Fan P r q v) : u = v := by
  obtain ⟨z,zq,zlow⟩ := lower_incident_center P r qr
  have white : P.part z = true := by
    cases c : P.part z
    · have high := fan_black_high P r a z zq c
      omega
    · rfl
  have separated {w} (f : Fan P r q w) : w ∉ G.neighbors z := by
    intro adj
    have high := fan_neighbor_high P r f zq (G.symmetric _ _ adj)
    omega
  exact (opposite_capacity P zq white a.2.1 b.2.1 a.1 b.1 (separated a) (separated b)).2

private theorem distinct_arm_corners {base base' h q p u v}
    (ne : base ≠ base') (pos : 0 < h) (a : Arm P r base h q u) (b : Arm P r base' h p v) : q ≠ p := by
  intro eq
  subst p
  have qr : q ≠ r := by
    intro eq
    have ht := doubleCut_arm_height P r a
    rw [eq,root_height] at ht
    omega
  have uv := same_continuing_fan P r qr (a.fan P r) (b.fan P r)
  subst v
  exact ne (doubleCut_arm_origin_unique P r a b)

/-- The port on a same-height cross-link is next to the incoming
ray port when it is two rim steps from the outgoing ray port. -/
def RibbonBack (q : Face G) (outgoing cross : Fin n) : Prop :=
  ∀ z ∈ q.val, P.part z = true → ¬Touch q.val z outgoing → Touch q.val z cross

theorem ribbonBack_of_two_steps {q : Face G} {u y x}
    (black : P.part u = false) (h₁ : Touch q.val u y) (h₂ : Touch q.val y x) (ne : x ≠ u) :
    RibbonBack P q u x := by
  intro z zq white far
  have qm := List.mem_toFinset.mp q.property
  have ally : P.part y = true := by simp [P.cross _ _ (touch_adj qm h₁),black]
  have alx : P.part x = false := by simp [P.cross _ _ (touch_adj qm h₂),ally]
  have uq := (touch_ends h₁).1
  have xq := (touch_ends h₂).2
  by_contra no
  have non {v} (vq : v ∈ q.val) (h : ¬Touch q.val z v) : v ∉ G.neighbors z :=
    fun adj => h (Disk.facial_induced adj zq vq)
  exact ne (opposite_capacity P zq white xq uq alx black (non xq no) (non uq far)).2

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

private theorem fan_in_root_class (ra : r.val ∈ A) {q u} (fan : Fan P r q u) : q.val ∈ A := by
  have same := fan_root_color P r (classColor (G := G) A B) (classColor_proper part ac bc cc) fan
  by_contra no
  by_cases mem : q.val ∈ B <;> norm_num [classColor,ra,no,mem] at same
  exact (by decide : (2 : ZMod 3) ≠ 0) same

private theorem next_in_root_class (ra : r.val ∈ A) {q u p z}
    (fan : Fan P r q u) (arr : Arrival P r q u p z) : p.val ∈ A := by
  have same := arrival_color P r (classColor (G := G) A B) (classColor_proper part ac bc cc) fan arr
  by_contra no
  by_cases mem : p.val ∈ B <;> norm_num [classColor,ra,no,mem] at same
  exact (by decide : (2 : ZMod 3) ≠ 0) same

/-- A diagonal crossing of two distinct same-level square-root arms
sweeps back to a second square incident with the source. -/
theorem ribbon_same_level_adjacent (ra : r.val ∈ A) (sq : r.val.length = 4)
    {base base' : Fin n} (different : base ≠ base')
    {h : ℕ} {q p qNext pNext : Face G} {u v z w x y : Fin n}
    (first : Arm P r base h q u) (second : Arm P r base' h p v)
    (outQ : Arrival P r q u qNext z) (outP : Arrival P r p v pNext w)
    (cross : RibbonPort q x p y) (back : RibbonBack P q u x) (front : Touch p.val v y) :
    Disk.AdjacentSquares G := by
  induction h generalizing q p qNext pNext u v z w x y with
  | zero =>
    cases first
    cases second
    exact False.elim (cross.2.2.2.1 cross.2.1)
  | succ h ih =>
    obtain ⟨q₀,u₀,z₀,priorQ,intoQ,farQ⟩ := arm_previous P r first
    obtain ⟨p₀,v₀,w₀,priorP,intoP,farP⟩ := arm_previous P r second
    have qA := fan_in_root_class P r part ac bc cc ra (first.fan P r)
    have pA := fan_in_root_class P r part ac bc cc ra (second.fan P r)
    have q₀A := fan_in_root_class P r part ac bc cc ra (priorQ.fan P r)
    have p₀A := fan_in_root_class P r part ac bc cc ra (priorP.fan P r)
    have hp := doubleCut_arm_height P r second
    have hq := doubleCut_arm_height P r first
    have hp₀ := doubleCut_arm_height P r priorP
    have hq₀ := doubleCut_arm_height P r priorQ
    rcases ribbonPort_triangle part ac bc cc qA q₀A pA (back z₀ intoQ.wedge.1 intoQ.wedge.2.1 farQ)
        (arrival_port P r (priorQ.fan P r) intoQ).symm cross with ⟨eq,_⟩|⟨a,b,l₁,tq,tp⟩
    · rw [eq] at hq₀
      omega
    have bNe : b ≠ v := by
      intro e
      have dest := ribbonPort_same_owner ac (e ▸ l₁.symm)
        (arrival_port P r (second.fan P r) outP) q₀A
        (next_in_root_class P r part ac bc cc ra (second.fan P r) outP)
      have rise := outP.unitRise
      rw [dest] at hq₀
      omega
    have beforeP := ribbonBack_of_two_steps P (second.fan P r).1 front tp bNe w₀
      intoP.wedge.1 intoP.wedge.2.1 farP
    rcases ribbonPort_triangle part ac bc cc pA q₀A p₀A beforeP.symm l₁.symm
        (arrival_port P r (priorP.fan P r) intoP).symm with ⟨eq,g,_,sg,bg,ag⟩|⟨c,d,l₂,qa,pb⟩
    · by_cases pos : 0 < h
      · exact False.elim (distinct_arm_corners P r different pos priorQ priorP eq)
      · have hzero : h = 0 := by omega
        subst h
        cases priorQ
        have gr : g ≠ r := fun e => l₁.2.2.2.1 (e ▸ bg)
        exact ⟨r,g,a,Ne.symm gr,sq,sg,l₁.1,ag⟩
    have cNe : c ≠ u₀ := by
      intro e
      have same := ribbonPort_same_owner ac (e ▸ l₂)
        (arrival_port P r (priorQ.fan P r) intoQ) p₀A qA
      rw [same] at hp₀
      omega
    exact ih priorQ priorP intoQ intoP l₂
      (ribbonBack_of_two_steps P (priorQ.fan P r).1 tq qa cNe) pb

/-- The cross-link from the exceptional lower tip to the other ray's
upper tip suffices to start the backwards sweep. This proves actual
square adjacency using only the square and hexagon face structure. -/
theorem ribbon_cross_level_adjacent (ra : r.val ∈ A) (sq : r.val.length = 4)
    {base base' : Fin n} (different : base ≠ base') {h : ℕ}
    {q p a b : Face G} {u v za zb x y : Fin n}
    (first : Arm P r base h q u) (second : Arm P r base' h p v)
    (outQ : Arrival P r q u a za) (outP : Arrival P r p v b zb)
    (cross : RibbonPort q x b y) (onQ : Touch q.val u x) (onB : Touch b.val zb y) :
    Disk.AdjacentSquares G := by
  have qA := fan_in_root_class P r part ac bc cc ra (first.fan P r)
  have pA := fan_in_root_class P r part ac bc cc ra (second.fan P r)
  have bA := next_in_root_class P r part ac bc cc ra (second.fan P r) outP
  have ha := outQ.unitRise
  have hq := doubleCut_arm_height P r first
  have hp := doubleCut_arm_height P r second
  rcases ribbonPort_triangle part ac bc cc bA qA pA onB.symm cross.symm
      (arrival_port P r (second.fan P r) outP).symm with ⟨eq,g,_,sg,yg,xg⟩|⟨x',y',l,xx',vy'⟩
  · by_cases pos : 0 < h
    · exact False.elim (distinct_arm_corners P r different pos first second eq)
    · have hzero : h = 0 := by omega
      subst h
      cases first
      have gr : g ≠ r := fun e => cross.2.2.2.1 (e ▸ yg)
      exact ⟨r,g,x,Ne.symm gr,sq,sg,cross.1,xg⟩
  have xNe : x' ≠ u := by
    intro e
    have same := ribbonPort_same_owner ac (e ▸ l) (arrival_port P r (first.fan P r) outQ)
      pA (next_in_root_class P r part ac bc cc ra (first.fan P r) outQ)
    rw [same] at hp
    omega
  exact ribbon_same_level_adjacent P r part ac bc cc ra sq different first second outQ outP l
    (ribbonBack_of_two_steps P (first.fan P r).1 onQ xx' xNe) vy'

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.ribbon_same_level_adjacent
#print axioms HeZhang.FacialMap.Sphere.Branch411.ribbon_cross_level_adjacent
