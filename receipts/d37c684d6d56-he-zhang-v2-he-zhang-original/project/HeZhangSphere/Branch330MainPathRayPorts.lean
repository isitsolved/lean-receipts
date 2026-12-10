import HeZhangSphere.Branch330MainPathRhombus
import Mathlib.Data.Fin.Tuple.Basic

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G} {A B C : List (List (Fin n))}

/-- Positive-level slots of an ascending path from the root up to a specified A face. -/
structure RayPorts (P Q : Bipartition G) (r : Face G)
    (A B : List (List (Fin n))) (h : ℕ) (a : Face G) where
  removed : Fin (h+1) → Edge G
  port : ∀ j, (tail Q (removed j)).val ∈ A ∧ (head Q (removed j)).val ∈ B ∧
    0 < load P (layerPotential P r (j.val+1)) (removed j)
  enter : MainArc Q r (head Q (removed 0))
  link : ∀ (i : ℕ) (hi : i+1 < h+1),
    MainArc Q (tail Q (removed ⟨i,by omega⟩)) (head Q (removed ⟨i+1,hi⟩))
  arrive : tail Q (removed (Fin.last h)) = a

private def RayPorts.snoc {a d : Face G} {h : ℕ}
    (old : RayPorts P Q r A B h a) (e : Edge G)
    (dA : d.val ∈ A) (gB : (head Q e).val ∈ B)
    (hit : 0 < load P (layerPotential P r (h+2)) e)
    (ed : tail Q e = d) (link : MainArc Q a (head Q e)) :
    RayPorts P Q r A B (h+1) d := by
  let out : Fin (h+1+1) → Edge G := Fin.snoc old.removed e
  have prior (j : Fin (h+1)) : out j.castSucc = old.removed j := by
    dsimp only [out]
    rw [Fin.snoc_castSucc]
  have final : out (Fin.last (h+1)) = e := Fin.snoc_last _ _
  refine ⟨out,?_,?_,?_,final ▸ ed⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [final,ed] using And.intro dA (And.intro gB hit)
    · rw [prior]; exact old.port i
  · have eq : out 0 = old.removed 0 := prior 0
    simpa only [eq] using old.enter
  · intro i hi
    by_cases smaller : i+1 < h+1
    · have before : out ⟨i,by omega⟩ = old.removed ⟨i,by omega⟩ :=
        prior ⟨i,by omega⟩
      have after : out ⟨i+1,hi⟩ = old.removed ⟨i+1,smaller⟩ := prior ⟨i+1,smaller⟩
      simpa only [before,after] using old.link i smaller
    · have eq : i = h := by omega
      subst i
      have before : out ⟨h,by omega⟩ = old.removed (Fin.last h) := prior (Fin.last h)
      have after : out ⟨h+1,hi⟩ = e := final
      simpa only [before,after,old.arrive] using link

private theorem follows_has_arrival {a d : Face G} {b y : Fin n}
    (fan : Fan P r d y) (follow : Follows P r a b d y) :
    ∃ w, Arrival P r a b d w := by
  obtain ⟨w,wD,adj,leftA,leftD,white,low,notRim⟩ := follow.witness
  have rim {i : Fin n} (touch : Touch d.val w i) : height P r (corner d) < height P r (center i) := by
    have adjWI := touch_adj (List.mem_toFinset.mp d.property) touch
    exact fan_black_high P r fan i (touch_ends touch).2 (by simp [P.cross _ _ adjWI,white])
  exact ⟨w,⟨⟨wD,white,low,fun _ => rim⟩,adj,leftA,leftD,follow.unitRise⟩⟩

private theorem arm_height {base h a b} (arm : Arm P r base h a b) :
    height P r (corner a) = 6*h := by
  induction arm with
  | start => simp [root_height]
  | step prior follow fan ih => rw [follow.unitRise,ih]; omega

/-- The actual low tip at the end of an A ray can be prescribed as
the A exit. All previous slots follow that same ray. -/
theorem ray_ports_to_wedge (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {k h : ℕ}
    (regular : ∀ (q : Face G) (i : ℕ), 0 < i → i ≤ k →
      height P r (corner q) = 6*i → arity P r q = 1)
    {d : Face G} {v : Fin n}
    (dA : d.val ∈ A) (lev : height P r (corner d) = 6*(h+1)) (hk : h+1 ≤ k)
    (wedge : LowWedge P r d v) :
    Nonempty (RayPorts P Q r A B h d) := by
  have proper := classColor_proper part ac bc cc
  have fanA {q : Face G} {b : Fin n} (fan : Fan P r q b) : q.val ∈ A :=
    main_class_A_iff.mp ((fan_root_color P r (classColor A B) proper fan).trans
      (main_class_A_iff.mpr ra))
  have route {base i a b} (arm : Arm P r base i a b) :
      ∀ {g : Face G} {w : Fin n}, g.val ∈ A → Arrival P r a b g w →
        i+1 ≤ k → Nonempty (RayPorts P Q r A B i g) := by
    induction arm with
    | start fan =>
      intro g w gA arrive hBound
      have zero := root_height P r
      have gLevel : height P r (corner g) = 6*(0+1) := by rw [arrive.unitRise,zero]
      obtain ⟨e,b,bB,hit,eg,eb,_,link⟩ :=
        arrival_main_path_step part orient step (h := 0) ra gA
          (regular g 1 (by decide) hBound gLevel) (by simpa using zero) fan arrive
      refine ⟨⟨fun _ => e,?_,?_,fun i hi => by omega,eg⟩⟩
      · intro j
        have val : j.val = 0 := by have := j.isLt; omega
        exact ⟨eg.symm ▸ gA,eb.symm ▸ bB,by simpa only [val] using hit⟩
      · simpa only [eb] using link

    | @step j a₀ b₀ a₁ b₁ before follow fan ih =>
      intro g w gA arrive hBound
      have aHeight := arm_height (before.step follow fan)
      have gLevel : height P r (corner g) = 6*(j+2) := by rw [arrive.unitRise,aHeight]; omega
      obtain ⟨z,prev⟩ := follows_has_arrival fan follow
      obtain ⟨old⟩ := ih (fanA fan) prev (by omega)
      obtain ⟨e,b,bB,hit,eg,eb,_,link⟩ := arrival_main_path_step part orient step (fanA fan) gA
        (regular g (j+2) (by omega) hBound gLevel) aHeight fan arrive
      exact ⟨old.snoc e gA (eb.symm ▸ bB) hit eg (eb.symm ▸ link)⟩
  obtain ⟨a,b,fan,arrival⟩ := low_wedge_predecessor P r wedge
  obtain ⟨base,i,arm,iHeight⟩ := every_fan_on_arm P r fan
  have hi := arrival.unitRise
  have eq : i = h := by omega
  subst i
  exact route arm dA arrival hk

/-- At a positive terminal band with equal wedge counts, an actual final
A ear can be reached through a high B wedge on the preceding layer. -/
theorem ray_ports_last_two (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {h : ℕ}
    (regular : ∀ (q : Face G) (i : ℕ), 0 < i → i ≤ h+2 →
      height P r (corner q) = 6*i → arity P r q = 1)
    (noCenter : ∀ x, ¬CenterPeak P r x)
    (count : (levelHighWedges P r (h+1)).card = (levelHighWedges P r (h+2)).card)
    (topWedge : ∀ g : Face G, g.val ∈ B → height P r (corner g) = 6*(h+2) →
      ∃ b, HighWedge P r g b)
    {d : Face G} {v : Fin n}
    (dA : d.val ∈ A) (lev : height P r (corner d) = 6*(h+2))
    (low : LowWedge P r d v) :
    ∃ path : RayPorts P Q r A B (h+1) d,
      ∃ b, HighWedge P r (head Q (path.removed (Fin.last h).castSucc)) b := by
  obtain ⟨a,u,fan,arr⟩ := low_wedge_predecessor P r low
  have ah : height P r (corner a) = 6*(h+1) := by have := arr.unitRise; omega
  have ar : a ≠ r := by intro eq; rw [eq,root_height] at ah; omega
  have aA : a.val ∈ A := main_class_A_iff.mp
    ((fan_root_color P r (classColor A B) (classColor_proper part ac bc cc) fan).trans
      (main_class_A_iff.mpr ra))
  have areg := regular a (h+1) (by omega) (by omega) ah
  obtain ⟨e,g,gB,pos,tailD,headG,atV,link⟩ := arrival_main_path_step part orient step aA dA
    (regular d (h+2) (by omega) le_rfl lev) ah fan arr
  have gh := positive_arc_layer P r _ pos _ (show g ∈ sides e by rw [main_sides Q e,headG]; simp)
  have greg := regular g (h+2) (by omega) le_rfl gh
  obtain ⟨b,high⟩ := topWedge g gB gh
  obtain ⟨q,x,w,_,prev⟩ := high_wedge_predecessor_of_equal noCenter
    (fun q hq => by rw [regular q (h+2) (by omega) le_rfl hq]; decide)
    count gh high
  obtain ⟨_,f,fpos,fa,fq⟩ := arrival_inward_preceding_port part ac bc cc orient step
    aA dA gB ah greg fan arr high prev pos tailD headG atV
  obtain ⟨a₀,u₀,oldFan,follow⟩ := fan_predecessor P r fan ar
  obtain ⟨z,previous⟩ := follows_has_arrival fan follow
  obtain ⟨before⟩ := ray_ports_to_wedge part ac bc cc ra orient step regular aA ah
    (by omega) previous.wedge
  have unique : ∃! j : Edge G, 0 < load P (layerPotential P r (h+1)) j ∧ tail Q j = a := by
    have p := regular_layer_ports P r areg ah
    rcases orient with rfl|rfl
    · exact p.1
    · simpa using p.2
  have eq := unique.unique ⟨(before.port (Fin.last h)).2.2,before.arrive⟩ ⟨fpos,fa⟩
  refine ⟨before.snoc e dA (headG.symm ▸ gB) pos tailD (headG.symm ▸ link),x,?_⟩
  change HighWedge P r (head Q (Fin.snoc (α := fun _ : Fin (h+2) => Edge G) before.removed e (Fin.last h).castSucc)) x
  rw [Fin.snoc_castSucc,eq,fq]
  exact prev.start

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.RayPorts
#print axioms HeZhang.FacialMap.Sphere.Branch330.ray_ports_to_wedge
#print axioms HeZhang.FacialMap.Sphere.Branch330.ray_ports_last_two
