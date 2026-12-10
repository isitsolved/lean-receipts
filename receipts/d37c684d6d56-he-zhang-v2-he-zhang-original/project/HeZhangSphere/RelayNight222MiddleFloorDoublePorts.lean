import HeZhangSphere.RelayNight222MiddleFloorSeedValues
import HeZhangSphere.Takeover222CompleteLateWhiteOuterSource

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private white_port_own_corners from HeZhangSphere.RelayNight222MiddleFloorPorts

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_saddle_port_on_own_seed
    {v w : Fin n} {t seed : Face G} (port : MixedPortSeed P r v t w seed)
    (white : P.part v = true) {k : ℕ} (vk : level P r v = k)
    (noTW : ¬Via (fun z => 6*k+4 < height P r z) (corner t) (center w))
    {e : Edge G} {a b : Face G} (side : sides e = {a,b}) (atV : atVertex v e)
    (aToT : Via (fun z => 6*k+4 < height P r z) (corner a) (corner t))
    (bToW : Via (fun z => 6*k+4 < height P r z) (corner b) (center w)) :
    a = seed := by
  have aOn : a ∈ sides e := by simp [side]
  have bOn : b ∈ sides e := by simp [side]
  have aFace := endpoints_on_face atV aOn
  have bFace := endpoints_on_face atV bOn
  obtain ⟨c,proper⟩ := face_three_color G
  have ab : a ≠ b := by
    intro eq
    have l : left G e ∈ sides e := by simp [sides]
    have r' : right G e ∈ sides e := by simp [sides]
    rw [side,eq] at l r'
    simp at l r'
    exact proper e (congrArg c (l.trans r'.symm))
  have height' {g : Face G} (vg : v ∈ g.val)
      (above : 6*k+4 < height P r (corner g)) : height P r (corner g) = 6*(k+1) := by
    have mod := height_mod P r (center v)
    have rad := height_of_radius P r vg
    simp [phase,white] at mod rad
    unfold level at vk
    omega
  obtain ⟨g,out,inner,ends⟩ := white_port_own_corners P r port white vk ab aFace bFace
    (height' aFace aToT.1) (height' bFace bToW.1)
  rcases ends with ⟨aEq,_⟩|⟨rfl,rfl⟩
  · exact aEq
  · exact (noTW (high_join (via_symm aToT) (strand_above P r inner aToT.1))).elim

/-- The same white-port edge used to evaluate the exterior seed also
transfers its original label to the actual shared component. -/
theorem RelayWalk.white_saddle_actual_seed_connection
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} {u v w : Fin n} {p t aSeed bSeed : Face G} {vs es}
    (walk : RelayWalk P r c i j p t vs es)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (aPort : MixedPortSeed P r u p w aSeed) (bPort : MixedPortSeed P r v t w bSeed)
    (bands : ∀ e ∈ es, RelayNight222MiddleBand P r u v w p t e)
    (none : saddles P r = ∅) (unique : ∀ x, CenterPeak P r x → x = w)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (wHigh : k < level P r w) (white : P.part v = true)
    (noPT : ¬Via (fun z => 6*k+4 < height P r z) (corner p) (corner t))
    (noTW : ¬Via (fun z => 6*k+4 < height P r z) (corner t) (center w)) :
    ∃ d ∈ es, ∃ b : Face G,
      sides d = {bSeed,b} ∧ ¬selected P r d ∧ atVertex v d ∧
      Via (fun z => 6*k+4 < height P r z) (corner bSeed) (corner t) ∧
      Via (fun z => 6*k+4 < height P r z) (corner b) (center w) := by
  obtain ⟨e,on,a,b,side,new,atV,toT,toW⟩ :=
    walk.white_saddle_added_component_edge P r proper first second aPort bPort bands
      none unique uk vk wHigh white noPT noTW
  have eq := white_saddle_port_on_own_seed P r bPort white vk noTW side atV toT toW
  subst a
  exact ⟨e,on,b,side,new,atV,toT,toW⟩

#print axioms RelayWalk.white_saddle_actual_seed_connection

end HeZhang.FacialMap.Sphere.Branch222
