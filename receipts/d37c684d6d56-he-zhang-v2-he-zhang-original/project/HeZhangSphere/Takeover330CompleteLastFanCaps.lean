import HeZhangSphere.Takeover330CompleteLastFans
import HeZhangSphere.Takeover330CompleteRoute

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

theorem full_ear_incident_level {h : ℕ} {v : Fin n} (ear : FullEar P r h v)
    {g : Face G} (vg : v ∈ g.val) : height P r (corner g) = 6*h := by
  have rad := height_of_radius P r vg
  simp [phase,ear.1] at rad
  have low := ear.2.2 g vg
  have ht := ear.2.1
  omega

/-- The B contact fixed by the entrance determines the opposite C
contact at the same fan. The C contact faces the A cap. -/
theorem chosen_fan_upper_C_faces_A
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (sq : r.val.length = 4) (tA : t.val ∈ A)
    {peaks : IntegerPeakPair P r t A B} {h : ℕ}
    (positive : 0 < h) (th : height P r (corner t) = 6*h)
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {a q : Face G} {u v : Fin n}
    (arr : Arrival P r a u t v)
    (qB : q.val ∈ B) (vq : v ∈ q.val) (qUpper : HasSaddleBContact peaks q) :
    ∃ c : Face G, c.val ∈ C ∧ u ∈ c.val ∧ v ∈ c.val ∧
      height P r (corner c) = height P r (corner t) ∧ ¬HasSaddleBContact peaks c := by
  obtain ⟨b,bW,bA⟩ := peaks.aRim
  have ear := full_ear_of_low_wedge th arr.wedge
  have vb := full_ear_touches_saddle_wedge sq positive th xy xW yW bW ear
  have qt : q ≠ t := fun e => main_A_not_B part tA (e ▸ qB)
  have bNotQ : b ∉ q.val := by
    intro bq
    obtain ⟨z,zq,zB⟩ := qUpper
    exact peaks.high_rim_not_split P r qt bq zq bA zB
  obtain ⟨g,c,gc,bg,vg,bc',vc'⟩ :=
    edge_faces (touch_adj (List.mem_toFinset.mp t.property) vb)
  obtain ⟨c,bc',vc,ct⟩ : ∃ c : Face G, b ∈ c.val ∧ v ∈ c.val ∧ c ≠ t := by
    by_cases eq : g = t
    · exact ⟨c,bc',vc',fun same => gc (eq.trans same.symm)⟩
    · exact ⟨g,bg,vg,eq⟩
  have cq : c ≠ q := fun eq => bNotQ (eq ▸ bc')
  have cC : c.val ∈ C := by
    have mem := part.symm.mem_iff.mp (List.mem_toFinset.mp c.property)
    simp only [List.mem_append] at mem
    rcases mem with (cA|cB)|cC
    · exact (ct (Subtype.ext (common_vertex_unique (cover_separates ac) cA tA vc arr.wedge.1))).elim
    · exact (cq (Subtype.ext (common_vertex_unique (cover_separates bc) cB qB vc vq))).elim
    · exact cC
  have uc := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew vc ct
  have hc := (full_ear_incident_level ear vc).trans th.symm
  exact ⟨c,cC,uc,vc,hc,fun ⟨z,zc,zB⟩ => peaks.high_rim_not_split P r ct bc' zc bA zB⟩

/-- There is a second fan at the last lower level, distinct from the
selected route fan and arriving through the other ear. -/
theorem last_lower_second_fan {h : ℕ} (positive : 0 < h)
    (th : height P r (corner t) = 6*(h+1))
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {a : Face G} {u v : Fin n} (fan : Fan P r a u) (arr : Arrival P r a u t v) :
    ∃ (a' : Face G) (u' v' : Fin n), Fan P r a' u' ∧ Arrival P r a' u' t v' ∧
      a' ≠ a ∧ v' ≠ v ∧ height P r (corner a') = 6*h := by
  obtain ⟨w,wW,wv⟩ : ∃ w, LowWedge P r t w ∧ w ≠ v := by
    by_cases eq : x = v
    · exact ⟨y,yW,fun ep => xy (eq.trans ep.symm)⟩
    · exact ⟨x,xW,eq⟩
  obtain ⟨a',u',afs,ars⟩ := low_wedge_predecessor P r wW
  have ht := arr.unitRise
  have hf := ars.unitRise
  exact ⟨a',u',w,afs,ars,Branch411.distinct_low_tips P r (by omega) afs fan ars arr wv,wv,by omega⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.chosen_fan_upper_C_faces_A
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_second_fan
