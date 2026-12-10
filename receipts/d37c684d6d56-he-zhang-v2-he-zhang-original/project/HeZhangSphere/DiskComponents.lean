import HeZhangSphere.DualSimple
import HeZhangSphere.GraphStatement

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

abbrev shoreGraph (G : Map n) (R : Fin n → Bool) :=
  (GraphModel.graph G).induce {x | R x = true}

private theorem split_nonconnected (R : Fin n → Bool) (h : ¬(shoreGraph G R).Preconnected) :
    ∃ C D : Fin n → Bool, (∃ u, C u = true) ∧ (∃ u, D u = true) ∧
      (∀ v, R v = (C v || D v)) ∧ (∀ v, C v = true → D v = false) ∧
      boundaryLength (G := G) R = boundaryLength (G := G) C + boundaryLength (G := G) D := by
  classical
  change ¬∀ u v, (shoreGraph G R).Reachable u v at h
  push_neg at h
  obtain ⟨a,b,ab⟩ := h
  let C (x : Fin n) := decide (∃ hx : R x = true, (shoreGraph G R).Reachable a ⟨x,hx⟩)
  let D (x : Fin n) := R x && !C x
  have incl {v} (hc : C v = true) : R v = true := (of_decide_eq_true hc).choose
  have ca : C a = true := decide_eq_true ⟨a.property,.refl _⟩
  have cb : C b = false := decide_eq_false (fun ⟨_,p⟩ => ab p)
  have union (v) : R v = (C v || D v) := by
    cases cv : C v <;> simp [D,cv]; exact incl cv
  have closed {u v} (hc : C u = true) (hr : R v = true) (uv : v ∈ G.neighbors u) : C v = true := by
    obtain ⟨hu,path⟩ := of_decide_eq_true hc
    exact decide_eq_true ⟨hr,path.trans (show (shoreGraph G R).Adj ⟨u,hu⟩ ⟨v,hr⟩ from uv).reachable⟩
  have edges (e : Edge G) :
      (e ∈ gateEdges G R ↔ e ∈ gateEdges G C ∨ e ∈ gateEdges G D) ∧
      ¬(e ∈ gateEdges G C ∧ e ∈ gateEdges G D) := by
    simp only [gateEdges_iff]
    let u := src G e
    let v := dst G e
    have uv : v ∈ G.neighbors u := adjacent G e.val
    have h₁ := fun (mu : C u = true) (mv : R v = true) => closed mu mv uv
    have h₂ := fun (mv : C v = true) (mu : R u = true) => closed mv mu (G.symmetric _ _ uv)
    have uc := @incl u
    have vc := @incl v
    change (R u ≠ R v ↔ C u ≠ C v ∨ D u ≠ D v) ∧ ¬(C u ≠ C v ∧ D u ≠ D v)
    cases ru : R u <;> cases rv : R v <;> cases cu : C u <;> cases cv : C v <;>
      simp [D,ru,rv,cu,cv] at h₁ h₂ uc vc ⊢
  have sep := Finset.disjoint_left.mpr (fun e he hd => (edges e).2 ⟨he,hd⟩)
  have U : gateEdges G R = gateEdges G C ∪ gateEdges G D :=
    Finset.ext fun e => (edges e).1.trans Finset.mem_union.symm
  exact ⟨C,D,⟨a,ca⟩,⟨b,by simp [D,cb,show R b = true from b.property]⟩,union,fun v hc => by simp [D,hc],
    by simp only [←gateEdges_card_eq,U,Finset.card_union_of_disjoint sep]⟩

theorem connected_of_five (R : Fin n → Bool) (small : boundaryLength (G := G) R ≤ 5) :
    (shoreGraph G R).Preconnected := by
  by_contra disconnected
  obtain ⟨C,D,⟨u,cu⟩,⟨v,dv⟩,_,sep,sum⟩ := split_nonconnected R disconnected
  have cv : C v = false := by cases h : C v <;> simp_all
  have low := at_least_three_crossings (G := G) C ⟨_,cu⟩ ⟨_,cv⟩
  have high := at_least_three_crossings (G := G) D ⟨_,dv⟩ ⟨_,sep u cu⟩
  omega

/-- With at most six boundary edges, a disconnected shore either consists
of two vertices or produces an actual nontrivial three-edge cut. -/
theorem six_components (R : Fin n → Bool) (small : boundaryLength (G := G) R ≤ 6)
    (outside : ∃ x, R x = false) (disc : ¬(shoreGraph G R).Preconnected) :
    (vertices R).card = 2 ∨ ∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun x => !T x) := by
  classical
  obtain ⟨C,D,⟨u,cu⟩,⟨v,dv⟩,union,sep,sum⟩ := split_nonconnected R disc
  obtain ⟨w,rw'⟩ := outside
  have cv : C v = false := by cases h : C v <;> simp_all
  have du := sep u cu
  obtain ⟨cw,dw⟩ : C w = false ∧ D w = false := by
    have := union w; cases a : C w <;> cases b : D w <;> simp_all
  have l := at_least_three_crossings (G := G) C ⟨_,cu⟩ ⟨_,cv⟩
  have r := at_least_three_crossings (G := G) D ⟨_,dv⟩ ⟨_,du⟩
  by_cases bigC : largeShore C
  · exact Or.inr ⟨C,by omega,bigC,v,w,by simp [cv],by simp [cw],fun eq => by simp [eq,dw] at dv⟩
  by_cases bigD : largeShore D
  · exact Or.inr ⟨D,by omega,bigD,u,w,by simp [du],by simp [dw],fun eq => by simp [eq,cw] at cu⟩
  have eq : vertices R = {u,v} := by
    ext x
    simp only [vertices,Finset.mem_filter,Finset.mem_univ,true_and,union,Bool.or_eq_true,
      Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.imp (fun cx => Classical.byContradiction (fun ne => bigC ⟨x,u,cx,cu,ne⟩))
      (fun dx => Classical.byContradiction (fun ne => bigD ⟨x,v,dx,dv,ne⟩)),
      fun h => h.elim (fun e => Or.inl (e ▸ cu)) (fun e => Or.inr (e ▸ dv))⟩
  have diff : u ≠ v := fun h => by simp [h,cv] at cu
  exact Or.inl (by simp [eq,diff])

theorem equality_of_disconnected_six (R : Fin n → Bool) (small : boundaryLength (G := G) R ≤ 6)
    (outside : ∃ x, R x = false) (three : 3 ≤ (vertices R).card)
    (disc : ¬(shoreGraph G R).Preconnected) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries := by
  rcases six_components R small outside disc with two | ⟨T,h,i,o⟩
  · omega
  · exact original_extrema_of_three_cut T h i o

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.connected_of_five
#print axioms HeZhang.FacialMap.Sphere.Disk.equality_of_disconnected_six
