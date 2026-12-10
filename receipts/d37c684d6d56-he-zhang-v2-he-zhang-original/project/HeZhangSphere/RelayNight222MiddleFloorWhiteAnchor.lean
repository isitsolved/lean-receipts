import HeZhangSphere.RelayNight222MiddleFloor
import HeZhangSphere.Assembly222WhiteFloor

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private ranked_root_corner_absent from HeZhangSphere.RelayNight222MiddleUnequal
open private first_saddle_root_black_origins from HeZhangSphere.RelayNight222MiddleFloor
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem GuardedRelayResidual.same_first_third_white_port_values
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (first : MixedExit P r u p w)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (white : P.part v = true)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) :
    (∀ x ∈ G.neighbors u, level P r x = level P r u → cut.bond.band ≤ cut.F x) ∧
    cut.bond.band ≤ cut.F v ∧
    (∀ {f : Face G} {x : Fin n}, Fan P r f x → level P r x = cut.bond.firstLayer →
      ∀ e : Edge G, atVertex x e → cut.bond.shore (left G e) = cut.bond.shore (right G e)) := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rColor : c r = 0 := by simp [c,classColor,ra]
  have positive : 0 < k := relay_first_layer_pos P r cut.bond
  have floor : k = min (level P r u) (level P r v) := by omega
  obtain ⟨mvA⟩ := source.movesA (k-1) (by omega)
  obtain ⟨mvC⟩ := source.movesC (k-1) (by omega)
  obtain ⟨valueA,_⟩ := cut.common_source_ears_at_band P r part ac bc cc ra sq different source
    positive floor.le mvA mvC fromSource aOld aCross aLayer
  obtain ⟨_,_,_,_,_,cEntry,_,_⟩ := source.ports
  obtain ⟨g,_,_,_,_,_,gSlot,whiteData⟩ := cEntry
  obtain ⟨b,_,bArm,two,_⟩ := whiteData white
  have gSlot' : cut.vc.reverse[2*k]? = some g := by simpa only [←vk] using gSlot
  have qg : q ≠ g := by
    intro eq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r third
    exact noFan b (eq.symm ▸ two.fan)
  have qColor := (third_base_color P r third c proper).trans rColor
  have qHeight : height P r (corner q) = 6*k :=
    (Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) uk.symm)
  have ordC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) :=
    by simpa using cut.orderC
  have qOff : q ∉ cut.vc := fun mem => ranked_root_corner_absent P r (by decide) qColor qHeight
    ordC gSlot' qg (List.mem_reverse.mpr mem)
  have initialMinimum (x : Fin n) (ux : x ∈ G.neighbors u) (lev : level P r x = level P r u) :
      cut.bond.band ≤ cut.F x := by
    have h := cut.walkA.terminal_third_rim_minimum P r cut.binary cut.loads proper rColor
      (by decide) (by decide) cut.walkB cut.walkC cut.simpleA cut.orderA third
      (source.terminalA q third) uk mvA qOff (cut.unit q)
        x (Third.same_level_neighbor_on_corner P r third ux lev)
    simpa only [valueA] using h
  obtain ⟨vValue,z,f,d,e,two',inC,_,_,zs,dHigh⟩ := cut.white_second_source_port_value_at_first_floor
    P r part ac bc cc ra sq different first source floor vk white fromSource aOld aCross aLayer
  let back := cut.walkC.reverse P r
  have zCol := (fan_root_color P r c proper two'.fan).trans rColor
  obtain ⟨_,j₀,_,zH,vH⟩ := two_thirds_trace P r two'
  have idx : j₀ = k := by unfold level at vk; omega
  have zHeight : height P r (corner z) = 6*k := zH.trans (congrArg (fun j => 6*j) idx)
  have zOn := back.edges_on P r c 0 2 (List.mem_reverse.mpr inC) zs
  have zg : z = g := Classical.byContradiction (fun ne =>
    ranked_root_corner_absent P r (by decide) zCol zHeight ordC gSlot' ne zOn)
  have nonroot : g ≠ r := by
    have h := arm_height P r bArm
    intro eq
    rw [eq,root_height] at h
    omega
  have db := nonroot_fan_center_unique P r nonroot (zg ▸ two'.fan) two.fan
  have bHigh : cut.bond.band+1 ≤ cut.F b := db ▸ dHigh
  refine ⟨initialMinimum,vValue,?_⟩
  have classify := first_saddle_root_black_origins P r sq different source.stopA source.stopC
  obtain ⟨base,z,baseOn,baseBlack,_,j,h,d,prev,arrival,_⟩ := third_terminal P r third
  have stop : StopsAt P r base (center u) := ⟨j,h,d,prev,.third arrival third⟩
  have baseEq : base = source.baseA := (classify base baseOn baseBlack).resolve_right
    (fun eq => different (Site.center.inj (single_stop P r (eq ▸ stop) source.stopC)))
  have jBound : j < k := by
    have hHeight := arm_height P r prev
    have rise : height P r (corner q) = height P r (corner h)+6 := arrival.unitRise
    omega
  intro f y fan yLevel d₀ onY
  obtain ⟨root,j',path,fh⟩ := every_fan_on_arm P r fan
  have jEq : j' = k := by
    have rad := height_of_radius P r fan.2.1
    have high := fan_black_high P r fan _ fan.2.1 fan.1
    have rem := height_mod P r (center y)
    simp [phase,fan.1] at rad rem
    unfold level at yLevel
    omega
  have arm : Arm P r root k f y := jEq ▸ path
  have rf := Arm.base_fan P r arm
  rcases classify root rf.2.1 rf.1 with left|right
  · have bound := stopped_arm_max_index P r prev (.third arrival third) ((left.trans baseEq.symm) ▸ arm)
    exact (Nat.not_le_of_gt jBound bound).elim
  · obtain ⟨_,eq⟩ := Arm.deterministic P r (right ▸ arm) (vk.symm ▸ bArm)
    apply Classical.byContradiction
    intro cross
    have yValue := onY.elim (fun h => h ▸ (cut.bond.flat d₀ cross).1)
      (fun h => h ▸ (cut.bond.flat d₀ cross).2)
    have value : cut.F y = cut.F b := congrArg cut.F eq
    linarith

#print axioms GuardedRelayResidual.same_first_third_white_port_values

end HeZhang.FacialMap.Sphere.Branch222
