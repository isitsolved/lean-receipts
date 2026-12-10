import HeZhangSphere.Branch222AdjacentProfile
import HeZhangSphere.Branch411TriangleSplit

namespace HeZhang.FacialMap.Sphere.Branch222
open Site TriangleRoot Branch411 Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- At exact face-root size the index has room for at most one strict
centroid peak besides the root. -/
theorem triangle_one_center_peak (white : P.part o = true)
    (size : (TriangleRoot.support P o).card = G.faces.length)
    (none : faceDefects P o = ∅) {u v : Fin n} (uo : u ≠ o) (vo : v ≠ o)
    (up : FaceCenterPeak P o u) (vp : FaceCenterPeak P o v) : u = v := by
  classical
  by_contra uv
  have a := triangle_peak_index P o white uo up.1 up.2
  have b := triangle_peak_index P o white vo vp.1 vp.2
  have point (w : Fin n) : faceMarkCount P o w + (if w = o then 1 else 0) +
      (if w = u then 1 else 0) + (if w = v then 1 else 0) ≤ faceSelectedDegree P o w + 1 := by
    by_cases wo : w = o
    · subst w
      have z := root_mark_le_degree P o white
      simp [Ne.symm uo,Ne.symm vo]; omega
    by_cases wu : w = u
    · subst w; simp [uo,uv]; omega
    by_cases wv : w = v
    · subst w; simp [vo,Ne.symm uv]; omega
    have miss : w ∉ faceDefects P o := by simp [none]
    have bound : faceMarkCount P o w ≤ faceSelectedDegree P o w + 1 := by
      simpa [faceDefects] using miss
    simpa [wo,wu,wv] using bound
  have all := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_root_selected_degree P o white] at all
  have e := triangular_marked_euler P o white
  have sphere := G.sphere
  rw [dart_count G] at sphere
  omega

/-- Follow an actual narrow high wedge. Either it gives an integral
strand or it reaches a strict centroid peak in the same upper region. -/
theorem adjacent_route_or_peak {q b} (wedge : FaceHighWedge P o q b)
    (rootWhite : P.part o = true) (high : dist P o (center o) < dist P o (corner q)) :
    (∃ p, FaceStrand P o q p ∧ Via (fun z => dist P o (corner q) < dist P o z) (center b) (corner p)) ∨
    ∃ v, v ≠ o ∧ FaceCenterPeak P o v ∧
      Via (fun z => dist P o (corner q) < dist P o z) (center b) (center v) := by
  classical
  let H := Finset.univ.sup (fun p : Face G => dist P o (corner p))
  have bounded (p : Face G) : dist P o (corner p) ≤ H :=
    Finset.le_sup (f := fun p : Face G => dist P o (corner p)) (Finset.mem_univ p)
  generalize eq : H - dist P o (corner q) = k
  induction k using Nat.strong_induction_on generalizing q b with
  | h k ih =>
    let region := fun z : Site G => dist P o (corner q) < dist P o z
    have bh : region (center b) := wedge.high
    rcases face_first_inward P o wedge with stop|⟨w,adj,stop|⟨p,a⟩⟩
    · exact Or.inr ⟨b,fun eq => by subst b; exact (Nat.lt_asymm high wedge.high),stop,bh,.refl⟩
    · have wh : region (center w) := wedge.high.trans (stop.2 b (G.symmetric _ _ adj))
      exact Or.inr ⟨w,fun eq => by subst w; exact (Nat.lt_asymm high wh),stop,bh,
        .single ⟨.across adj,bh,wh⟩⟩
    have rise := a.rise
    have rad := triangle_radius P o a.target
    have low := a.whiteLow
    simp [phase,a.white] at rad
    have wh : region (center w) := by unfold region; omega
    have ph : region (corner p) := by unfold region; omega
    have first : Via region (center b) (corner p) :=
      ⟨bh,(Relation.ReflTransGen.single ⟨Spoke.across adj,bh,wh⟩).tail ⟨.back a.target,wh,ph⟩⟩
    rcases a.continues P o rootWhite with peak|⟨u,next⟩
    · exact Or.inl ⟨p,.extend a (.peak peak),first⟩
    have bound := bounded p
    have up : dist P o (center o) < dist P o (corner p) := by omega
    have uh : region (center u) := ph.trans next.high
    have middle := first.2.tail ⟨Spoke.out next.onFace,ph,uh⟩
    rcases ih _ (show H - dist P o (corner p) < k by omega) next up rfl with ⟨t,path,walk⟩|⟨v,vo,stop,walk⟩
    · exact Or.inl ⟨t,.extend a path,bh,middle.trans
        (walk.2.mono (fun _ _ e => ⟨e.1,ph.trans e.2.1,ph.trans e.2.2⟩))⟩
    · exact Or.inr ⟨v,vo,stop,bh,middle.trans
        (walk.2.mono (fun _ _ e => ⟨e.1,ph.trans e.2.1,ph.trans e.2.2⟩))⟩

/-- At least one actual arm of a balanced adjacent square saddle reaches
an integer peak. Two fractional terminations would have to be the same
centroid, contradicting separation of the two strict upper regions. -/
theorem adjacent_integral_strand (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (saddle : 2 < faceDegree P o q) (size : (TriangleRoot.support P o).card = G.faces.length) :
    ∃ p : Face G, FaceStrand P o q p := by
  have no : o ∉ q.val := fun oq => by rw [root_corner_degree P o white oq] at saddle; omega
  have pos : 0 < dist P o (corner q) := Nat.pos_of_ne_zero (fun z => no ((triangle_corner_zero P o q).mp z))
  have mod := residue P o (corner q)
  simp only [phase] at mod
  have oz : dist P o (center o) = 4 := by simp [at_incident_center P o oi oi,phase,white]
  have high : dist P o (center o) < dist P o (corner q) := by omega
  have none := face_saddle_no_defects P o white oi oj ij si sj saddle
  obtain ⟨b,d,bd,wb,wd⟩ := face_saddle_high_pair P o white oi oj ij si sj saddle
  rcases adjacent_route_or_peak P o wb white high with ⟨p,path,_⟩|⟨u,uo,up,w⟩
  · exact ⟨p,path⟩
  rcases adjacent_route_or_peak P o wd white high with ⟨p,path,_⟩|⟨v,vo,vp,w'⟩
  · exact ⟨p,path⟩
  have uv := triangle_one_center_peak P o white size none uo vo up vp
  subst v
  exact False.elim (triangle_integer_split P o wb wd bd high ⟨w.1,w.2.trans (via_symm w').2⟩)

#print axioms triangle_one_center_peak
#print axioms adjacent_route_or_peak
#print axioms adjacent_integral_strand
end HeZhang.FacialMap.Sphere.Branch222
