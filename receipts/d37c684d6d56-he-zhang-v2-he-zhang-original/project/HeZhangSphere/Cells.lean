import HeZhang.DartOwner
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.ZMod.Basic

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} (G : Map n)

abbrev Face := ↥G.faces.toFinset
abbrev Dart := ↥(G.faces.flatMap darts).toFinset
abbrev Edge := {d : Dart G // d.val.1 < d.val.2}

instance : Fintype (Edge G) := inferInstanceAs (Fintype {d : Dart G // _})

theorem memDart (d : Dart G) : d.val ∈ G.faces.flatMap darts := List.mem_toFinset.mp d.property

theorem adjacent (d : Dart G) : d.val.2 ∈ G.neighbors d.val.1 :=
  dart_iff.mpr (List.mem_flatMap.mp (memDart G d))

def reverseDart (d : Dart G) : Dart G :=
  ⟨(d.val.2,d.val.1),List.mem_toFinset.mpr (List.mem_flatMap.mpr
    (dart_iff.mp (G.symmetric _ _ (adjacent G d))))⟩

@[simp] theorem reverse_reverse (d : Dart G) : reverseDart G (reverseDart G d) = d := rfl

theorem unequal (d : Dart G) : d.val.1 ≠ d.val.2 := by
  intro eq
  exact (G.simple _).2 (eq ▸ adjacent G d)

def orientations : Edge G ⊕ Edge G ≃ Dart G where
  toFun := Sum.elim Subtype.val (fun e => reverseDart G e.val)
  invFun d := if h : d.val.1 < d.val.2 then .inl ⟨d,h⟩ else
    .inr ⟨reverseDart G d,lt_of_le_of_ne (le_of_not_gt h) (unequal G d).symm⟩
  left_inv e := by
    cases e with
    | inl e => simp [e.property]
    | inr e =>
      have h : ¬ (reverseDart G e.val).val.1 < (reverseDart G e.val).val.2 :=
        not_lt_of_gt e.property
      simp [h]
  right_inv d := by dsimp; split <;> rfl

def faceOf (d : Dart G) : Face G := ⟨owner G d.val.1 d.val.2,by
  obtain ⟨f,hf,hd⟩ := List.mem_flatMap.mp (memDart G d)
  simpa [owner_of_mem G hf hd] using hf⟩

theorem faceOf_eq {f : Face G} {d : Dart G} :
    faceOf G d = f ↔ d.val ∈ darts f.val := by
  obtain ⟨g,hg,hd⟩ := List.mem_flatMap.mp (memDart G d)
  have eq : (faceOf G d).val = g := owner_of_mem G hg hd
  constructor
  · intro h; rw [← h,eq]; exact hd
  · intro h; exact Subtype.ext (owner_of_mem G (List.mem_toFinset.mp f.property) h)

theorem card_euler : n + Fintype.card (Face G) = Fintype.card (Edge G) + 2 := by
  have hf : Fintype.card (Face G) = G.faces.length := by
    exact (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  have hd : Fintype.card (Dart G) = (G.faces.flatMap darts).length := by
    exact (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (darts_nodup G))
  have he := Fintype.card_congr (orientations G)
  rw [Fintype.card_sum] at he
  have := G.sphere
  omega

end HeZhang.FacialMap.Sphere
