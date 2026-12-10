import HeZhangSphere.RelayNight222MiddleFloorWhiteOuter
import HeZhangSphere.RelayNight222MiddleFloorSuccessorSeeds
import HeZhangSphere.Assembly222OriginCompatibility
import HeZhangSphere.Takeover222CompleteLateWhiteInner

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private third_neighbor_low_flanks from HeZhangSphere.RelayNight222MiddlePortRim
open private late_white_plan_corner_eq from HeZhangSphere.Takeover222CompleteLateWhiteInner
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private corner_lower_level from HeZhangSphere.Split222RelayBelowCoarea
open private two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem same_first_third_entrance_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q g : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (gh : height P r (corner g) = 6*(k+1))
    (anchor : ∀ x ∈ G.neighbors u, level P r x = k → cut.bond.band ≤ cut.F x)
    {x : Fin n} (xg : x ∈ g.val) (ux : x ∈ G.neighbors u)
    (noT : ¬Via (fun z => 6*k+4 < height P r z) (corner g) (corner t)) :
    ∀ b, HighWedge P r g b → cut.bond.band+1 ≤ cut.F b := by
  have xWhite : P.part x = true := by simp [P.cross _ _ ux,third.black]
  have xLevel : level P r x = k := by
    have low := corner_lower_level P r xg (show 6*k < height P r (corner g) by omega)
    rcases level_step r ux third.black with lev|lev <;> omega
  have qHeight := Third.corner_height_eq_layer P r third
  have flank := third_neighbor_low_flanks P r third (qHeight.trans (congrArg (fun n => 6*n) uk)) gh ux
  intro b wedge
  rw [cut.same_first_narrow_rise P r part ac bc cc qa qb qc ra sq none pb tc first second source
    uk vk gh wedge xg xWhite flank (.inr ⟨q,third⟩) (.inl noT)]
  exact add_le_add_right (anchor x ux xLevel) 1

/-- A white side's actual common seed has the other nonroot color. -/
private theorem white_common_seed_color
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {v w : Fin n} {p seed g : Face G}
    (port : MixedPortSeed P r v p w seed) (white : P.part v = true)
    (vOn : v ∈ g.val) (gHeight : height P r (corner g) = 6*(level P r v+1))
    (path : Strand P r g (center w))
    (apart : ¬Via (fun z => 6*level P r v+4 < height P r z) (corner p) (center w)) :
    c g ≠ c r := by
  cases port with
  | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
  | @twoThirds b v w q a seed h p two ne bs vs bh vh out inside =>
    obtain ⟨origin,j,_,_,vH⟩ := two_thirds_trace P r two
    have idx : j = level P r v := by unfold level; omega
    have heights (f : Face G) (bf : b ∈ f.val) (vf : v ∈ f.val) :
        height P r (corner f) = 6*(level P r v+1) := by
      have := (two_thirds_higher P r two bf vf).1
      omega
    have eq := late_white_plan_corner_eq P r two vh vs out inside (heights h bh vh) (heights seed bs vs)
      apart vOn path gHeight
    subst g
    have off : h ≠ q := fun eq => two.outside (eq ▸ vh)
    intro tag
    exact off (around_distinct G c proper bh two.fan.2.1
      (tag.trans (fan_root_color P r c proper two.fan).symm))

theorem MixedPortSeed.white_outer_seed_unique
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {v w : Fin n} {p g h : Face G} (notRoot : c p ≠ c r)
    (none : saddles P r = ∅) (white : P.part v = true)
    (first : MixedPortSeed P r v p w g) (second : MixedPortSeed P r v p w h)
    (apart : ¬Via (fun z => 6*level P r v+4 < height P r z) (corner p) (center w)) :
    g = h := by
  have gHeight := first.seed_height P r proper notRoot none
  have hHeight := second.seed_height P r proper notRoot none
  cases first with
  | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
  | @twoThirds b v w q a g f p two neq bg vg bf vf out inside =>
    obtain ⟨origin,j,_,_,vH⟩ := two_thirds_trace P r two
    have idx : j = level P r v := by unfold level; omega
    have fHeight : height P r (corner f) = 6*(level P r v+1) := by
      have := (two_thirds_higher P r two bf vf).1
      omega
    cases second with
    | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
    | twoThirds _ _ _ vh _ _ out' _ =>
      exact (late_white_plan_corner_eq P r two vg vf inside out gHeight fHeight
        (fun path => apart (via_symm path)) vh out' hHeight).symm

/-- Any actual white common seed starts one unit above the bond value. -/
theorem GuardedRelayResidual.same_first_white_common_entrance_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w z : Fin n} {p t g : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k) (zk : level P r z = k)
    (noPW : ¬Via (fun z => 6*k+4 < height P r z) (corner p) (center w))
    (noTW : ¬Via (fun z => 6*k+4 < height P r z) (corner t) (center w))
    {a : Face G} (port : MixedPort P r z a w)
    (white : P.part z = true) (value : cut.bond.band ≤ cut.F z)
    (zg : z ∈ g.val) (gh : height P r (corner g) = 6*(k+1))
    (path : Strand P r g (center w)) :
    ∀ b, HighWedge P r g b → cut.bond.band+1 ≤ cut.F b := by
  have flank := port.white_high_corner_low_flanks P r white zg zk gh
  have toW := strand_above P r path (show 6*k+4 < height P r (corner g) by omega)
  intro b wedge
  rw [cut.same_first_narrow_rise P r part ac bc cc qa qb qc ra sq none pb tc first second source uk vk gh
    wedge zg white flank (.inl (fun p => noPW (high_join (via_symm p) toW)))
    (.inl (fun t => noTW (high_join (via_symm t) toW)))]
  exact add_le_add_right value 1

#print axioms same_first_third_entrance_value
#print axioms MixedPortSeed.white_outer_seed_unique
#print axioms GuardedRelayResidual.same_first_white_common_entrance_value

end HeZhang.FacialMap.Sphere.Branch222
