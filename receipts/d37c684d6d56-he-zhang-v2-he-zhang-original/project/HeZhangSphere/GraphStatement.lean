import HeZhangSphere.GraphTransport

namespace HeZhang.FacialMap.GraphModel
variable {n : ℕ}

instance graphDec (G : Map n) : DecidableRel (graph G).Adj := fun x y =>
  inferInstanceAs (Decidable (y ∈ G.neighbors x))

private theorem original_degree (G : Map n) (x : Fin n) : (graph G).degree x = 3 := by
  have h : (graph G).neighborFinset x = (G.neighbors x).toFinset := by
    ext y; simp [graph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,List.toFinset_card_of_nodup (G.simple x).1,
    G.cubic]

private theorem original_connected (G : Map n) (S : Finset (Fin n)) (small : S.card ≤ 2) :
    ((graph G).induce ((↑S : Set _)ᶜ)).Preconnected := by
  intro a b
  have ha : a.val ∉ S.toList := fun h => a.property (Finset.mem_toList.mp h)
  have hb : b.val ∉ S.toList := fun h => b.property (Finset.mem_toList.mp h)
  have walk := G.connected S.toList (by simpa using small) _ _ ha hb
  have convert {v} (p : Reach (fun x y => y ∈ G.neighbors x) S.toList a.val v) :
      ∃ hv : v ∉ S, ((graph G).induce ((↑S : Set _)ᶜ)).Reachable a ⟨v,hv⟩ := by
    induction p with
    | start _ => exact ⟨a.property,.refl _⟩
    | @step u v _ adj live ih =>
      obtain ⟨hu,ih⟩ := ih
      have hv : v ∉ S := by simpa using live
      exact ⟨hv,ih.trans (show ((graph G).induce ((↑S : Set _)ᶜ)).Adj ⟨u,hu⟩ ⟨v,hv⟩
        from adj).reachable⟩
  exact (convert walk).choose_spec

/-- Recover the unlabelled spherical presentation from every input Map. -/
def ofMap (G : Map n) : PlaneInput (graph G) where
  order := by simpa using G.order
  cubic := original_degree G
  connected := original_connected G
  faces := G.faces
  facial := G.facial
  uniqueDarts := darts_nodup G
  incidence x y := by
    change (x,y) ∈ G.faces.flatMap darts ↔ y ∈ G.neighbors x
    exact List.mem_flatMap.trans dart_iff.symm
  euler := by
    have degrees := (graph G).sum_degrees_eq_twice_card_edges
    simp only [original_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at degrees
    have eu := G.sphere
    rw [dart_count] at eu
    rw [Fintype.card_fin]
    omega

/-- Universal original equality for a simple graph on any finite vertex type
given its spherical oriented facial boundaries. -/
def Universal.{u} := ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (P : PlaneInput H), ∃ cf clar fries,
    leastSize (completeSize H) cf ∧ greatestSize (packingSize H P.faces true) clar ∧
    greatestSize (packingSize H P.faces false) fries ∧ cf = clar + fries

private theorem transferLeast {p q : ℕ → Prop} {k : ℕ} (h : ∀ j, p j ↔ q j) :
    leastSize p k ↔ leastSize q k := by
  simp only [leastSize,← h]

private theorem transferGreatest {p q : ℕ → Prop} {k : ℕ} (h : ∀ j, p j ↔ q j) :
    greatestSize p k ↔ greatestSize q k := by
  simp only [greatestSize,← h]

/-- The quantifier over Fin is sufficient for the arbitrary-type presentation. -/
theorem universal_of_allClasses (h : AllClasses) : Universal.{u} := by
  intro V _ _ H _ P
  obtain ⟨k,a,b,hk,ha,hb,eq⟩ := h _ (toMap P (Fintype.equivFin V))
  exact ⟨k,a,b,(transferLeast (completeSize_input P)).2 hk,
    (transferGreatest (packingSize_input P true)).2 ha,
    (transferGreatest (packingSize_input P false)).2 hb,eq⟩

/-- Both descriptions have the same theorem, with the standard perfect
matching subgraphs and finite sets of unordered edges. -/
theorem allClasses_iff_universal : AllClasses ↔ Universal.{0} := by
  refine ⟨universal_of_allClasses,fun h n G => ?_⟩
  obtain ⟨k,a,b,hk,ha,hb,eq⟩ := h _ (graph G) (ofMap G)
  exact ⟨k,a,b,(transferLeast (cfSize_iff G)).2 hk,
    (transferGreatest (faceSize_iff G true)).2 ha,
    (transferGreatest (faceSize_iff G false)).2 hb,eq⟩

/-- Unconditional lower bound on the standard graph, with all extrema
attained, uniformly in the vertex type. -/
theorem original_lower {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (P : PlaneInput H) : ∃ cf clar fries,
    leastSize (completeSize H) cf ∧ greatestSize (packingSize H P.faces true) clar ∧
    greatestSize (packingSize H P.faces false) fries ∧ clar + fries ≤ cf := by
  obtain ⟨k,a,b,hk,ha,hb,le⟩ := Sphere.he_zhang_lower (toMap P (Fintype.equivFin V))
  exact ⟨k,a,b,(transferLeast (completeSize_input P)).2 hk,
    (transferGreatest (packingSize_input P true)).2 ha,
    (transferGreatest (packingSize_input P false)).2 hb,le⟩

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.allClasses_iff_universal
#print axioms HeZhang.FacialMap.GraphModel.original_lower
