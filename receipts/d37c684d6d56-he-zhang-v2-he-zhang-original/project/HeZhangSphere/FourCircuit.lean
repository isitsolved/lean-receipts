import HeZhangSphere.RimParity
import HeZhangSphere.CircuitCut

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

theorem face_other_on_edge {e : Edge G} {a : Face G} (h : a ∈ sides e) :
    ∃ b : Face G, a ≠ b ∧ sides e = {a,b} := by
  obtain ⟨c,pr⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun q => pr e (congrArg c q)
  rcases Finset.mem_insert.mp h with rfl|hb
  · exact ⟨_,ne,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hb
    exact ⟨_,ne.symm,Finset.pair_comm ..⟩

private theorem another_gate {R : Fin n → Bool} (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    {f : Face G} {e : Edge G} (he : e ∈ gateEdges G R) (fs : f ∈ sides e) :
    ∃ d : Edge G, d ∈ gateEdges G R ∧ f ∈ sides d ∧ d ≠ e ∧
      ∀ k ∈ gateEdges G R, f ∈ sides k → k = e ∨ k = d := by
  obtain ⟨u,v,ne,eq⟩ := two_gates_at_face count (side_mixed he fs)
  have hit : e ∈ (gateEdges G R).filter (fun a => f ∈ sides a) := Finset.mem_filter.mpr ⟨he,fs⟩
  have all (k : Edge G) : (k ∈ gateEdges G R ∧ f ∈ sides k) ↔ k = u ∨ k = v := by
    have atK := Finset.ext_iff.mp eq k
    simpa only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] using atK
  rcases (all e).mp (Finset.mem_filter.mp hit) with rfl|rfl
  · have p := (all v).mpr (Or.inr rfl)
    exact ⟨v,p.1,p.2,ne.symm,fun k kg ks => (all k).mp ⟨kg,ks⟩⟩
  · have p := (all u).mpr (Or.inl rfl)
    exact ⟨u,p.1,p.2,ne,fun k kg ks => ((all k).mp ⟨kg,ks⟩).symm⟩

/-- The crossing edges of a four-edge primal cut form an actual simple
four-cycle in the dual, together with its four named rim faces. -/
theorem dual_rim_four {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4) :
    ∃ (a b c d : Face G) (e f g h : Edge G), [a,b,c,d].Nodup ∧
      gateEdges G R = {e,f,g,h} ∧ mixedFaces G R = {a,b,c,d} ∧
      sides e = {a,b} ∧ sides f = {b,c} ∧ sides g = {c,d} ∧ sides h = {d,a} := by
  classical
  have ec : (gateEdges G R).card = 4 := (gateEdges_card_eq R).trans four
  have fc := (curvature_of_four R four).1
  have count := fc.trans four.symm
  obtain ⟨e,eg⟩ := Finset.card_pos.mp (show 0 < (gateEdges G R).card by omega)
  let a := left G e
  obtain ⟨b,ab,es⟩ := face_other_on_edge (show a ∈ sides e by simp [a,sides])
  obtain ⟨f,fg,bf,fe,bAll⟩ := another_gate count eg (show b ∈ sides e by simp [es])
  obtain ⟨c,bc,fs⟩ := face_other_on_edge bf
  obtain ⟨h,hg,ah,he,aAll⟩ := another_gate count eg (show a ∈ sides e by simp [es])
  obtain ⟨d,ad,hs'⟩ := face_other_on_edge ah
  have hs : sides h = {d,a} := hs'.trans (Finset.pair_comm ..)
  have ac : a ≠ c := fun eq => fe (sides_injective (by rw [fs,es,←eq,Finset.pair_comm]))
  have bd : b ≠ d := fun eq => he (sides_injective (by rw [hs',es,←eq]))
  have fh : f ≠ h := fun eq => by
    have aHit : a ∈ sides f := eq.symm ▸ ah
    simp [fs,ab,ac] at aHit
  have first : ({e,f,h} : Finset (Edge G)) ⊆ gateEdges G R := by
    intro k hk
    rcases (show k = e ∨ k = f ∨ k = h by simpa using hk) with rfl|rfl|rfl <;> assumption
  have firstCard : ({e,f,h} : Finset (Edge G)).card = 3 := by simp [fe.symm,he.symm,fh]
  have remain := Finset.card_sdiff_add_card_eq_card first
  rw [firstCard,ec] at remain
  obtain ⟨g,gg⟩ := Finset.card_pos.mp (show 0 < (gateEdges G R \ {e,f,h}).card by omega)
  obtain ⟨live,new⟩ := Finset.mem_sdiff.mp gg
  have ge : g ≠ e := fun eq => new (by simp [eq])
  have gf : g ≠ f := fun eq => new (by simp [eq])
  have gh : g ≠ h := fun eq => new (by simp [eq])
  have na : a ∉ sides g := fun h => (aAll g live h).elim ge gh
  have nb : b ∉ sides g := fun h => (bAll g live h).elim ge gf
  have cd : c ≠ d := by
    intro same
    have hc : c ∈ sides h := by rw [hs,←same]; simp
    obtain ⟨k,_,_,no,all⟩ := another_gate count fg (show c ∈ sides f by simp [fs])
    have kh : k = h := ((all h hg hc).resolve_left fh.symm).symm
    have nc : c ∉ sides g := fun q => (all g live q).elim gf (fun eq => gh (eq.trans kh))
    have outer : ∃ v : Face G, v ∉ ({a,b,c} : Finset (Face G)) ∧
        ∀ u ∈ sides g, u = v := by
      let used : Finset (Face G) := {a,b,c}
      have sub : used ⊆ mixedFaces G R := by
        intro v hv
        rcases (show v = a ∨ v = b ∨ v = c by simpa [used] using hv) with rfl|rfl|rfl
        · exact side_mixed eg (by simp [es])
        · exact side_mixed eg (by simp [es])
        · exact side_mixed fg (by simp [fs])
      have single := Finset.card_sdiff_add_card_eq_card sub
      have three : used.card = 3 := by simp [used,ab,ac,bc]
      rw [three,fc] at single
      obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (mixedFaces G R \ used).card = 1 by omega)
      have hit (u) (hu : u ∈ sides g) : u ∈ mixedFaces G R \ used :=
        Finset.mem_sdiff.mpr ⟨side_mixed live hu,by
          intro hu'
          rcases (show u = a ∨ u = b ∨ u = c by simpa [used] using hu') with rfl|rfl|rfl
          · exact na hu
          · exact nb hu
          · exact nc hu⟩
      exact ⟨v,(Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v)).2,
        fun u hu => Finset.mem_singleton.mp (hv ▸ hit u hu)⟩
    obtain ⟨v,_,only⟩ := outer
    obtain ⟨w,ne,eq⟩ := face_other_on_edge (show left G g ∈ sides g by simp [sides])
    exact ne ((only _ (by simp [sides])).trans (only _ (by simp [eq])).symm)
  have fsub : ({a,b,c,d} : Finset (Face G)) ⊆ mixedFaces G R := by
    intro z hz
    rcases (show z = a ∨ z = b ∨ z = c ∨ z = d by simpa using hz) with rfl|rfl|rfl|rfl
    · exact side_mixed eg (by simp [es])
    · exact side_mixed eg (by simp [es])
    · exact side_mixed fg (by simp [fs])
    · exact side_mixed hg (by simp [hs])
  have MF := (Finset.eq_of_subset_of_card_le fsub (by rw [fc]; simp [ab,ac,ad,bc,bd,cd])).symm
  have gOnly (q : Face G) (hq : q ∈ sides g) : q = c ∨ q = d := by
    have m := side_mixed live hq
    rw [MF] at m
    rcases (show q = a ∨ q = b ∨ q = c ∨ q = d by simpa using m) with rfl|rfl|rfl|rfl
    · exact False.elim (na hq)
    · exact False.elim (nb hq)
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨w,ne,we⟩ := face_other_on_edge (show left G g ∈ sides g by simp [sides])
  have gs : sides g = {c,d} := by
    rcases gOnly (left G g) (by simp [sides]) with q|q <;> rcases gOnly w (by simp [we]) with r|r
    · exact False.elim (ne (q.trans r.symm))
    · rw [we,q,r]
    · rw [we,q,r,Finset.pair_comm]
    · exact False.elim (ne (q.trans r.symm))
  have esub : ({e,f,g,h} : Finset (Edge G)) ⊆ gateEdges G R := by
    intro z hz
    rcases (show z = e ∨ z = f ∨ z = g ∨ z = h by simpa using hz) with rfl|rfl|rfl|rfl <;> assumption
  have EG := (Finset.eq_of_subset_of_card_le esub (by rw [ec]; simp [fe.symm,he.symm,ge.symm,fh,gf.symm,gh])).symm
  exact ⟨a,b,c,d,e,f,g,h,by simp [ab,ac,ad,bc,bd,cd],EG,MF,es,fs,gs,hs⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.dual_rim_four
