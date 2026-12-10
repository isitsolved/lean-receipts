import HeZhangSphere.Parallel330AdjacentHighOne
import HeZhangSphere.Parallel330AdjacentCutHeight

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- The black junction and both white ports live in the original band of
the central face. The outward faces at the white ports are one band
higher. -/
theorem adjacent_high_one_junction_band {q u v : Face G} {b x y : Fin n} {m : ℕ}
    (black : P.part b = false) (tx : Touch q.val b x) (ty : Touch q.val b y)
    (xu : x ∈ u.val) (yv : y ∈ v.val)
    (qHeight : dist P o (corner q) = 6*m)
    (uHeight : dist P o (corner u) = 6*(m+1))
    (vHeight : dist P o (corner v) = 6*(m+1))
    (blackHigh : dist P o (corner q) < dist P o (center b)) :
    dist P o (center b) = 6*m+2 ∧ band P o b = m ∧ band P o x = m ∧ band P o y = m := by
  have bh := triangle_radius P o (Fold.touch_ends tx).1
  simp [phase,black,qHeight] at bh
  have center : dist P o (center b) = 6*m+2 := by omega
  have bw : band P o b = m := by unfold band; omega
  have whiteBand {g : Face G} {z : Fin n} (tz : Touch q.val b z) (zg : z ∈ g.val)
      (gh : dist P o (corner g) = 6*(m+1)) : band P o z = m := by
    have adj := touch_adj (List.mem_toFinset.mp q.property) tz
    have white : P.part z = true := by simp [P.cross _ _ adj,black]
    have qr := triangle_radius P o (Fold.touch_ends tz).2
    have gr := triangle_radius P o zg
    simp [phase,white,qHeight] at qr
    simp [phase,white,gh] at gr
    unfold band
    omega
  exact ⟨center,bw,whiteBand tx xu uHeight,whiteBand ty yv vHeight⟩

/-- If a missed cut crosses an old selected edge, one of the inward repairs
must have lowered its black endpoint. The three local junction vertices
have sealed stars, so the missed level is above the junction. -/
theorem adjacent_high_one_guard {F f h : Fin n → ℚ} (white : P.part o = true)
    {q u v : Face G} {b x y : Fin n} {m : ℕ} (xy : x ≠ y)
    (tx : Touch q.val b x) (ty : Touch q.val b y)
    (rep₁ : FaceCutRepair P o u f) (rep₂ : FaceCutRepair P o v h)
    (first : 6*(m+1) ≤ dist P o (corner u)) (second : 6*(m+1) ≤ dist P o (corner v))
    (shape : ∀ z, F z = trianglePotential P o z ∨ F z = trianglePotential P o z - 1)
    (source : ∀ z, z ≠ b → z ≠ x → z ≠ y → F z = f z ∨ F z = h z)
    {s : Face G → Bool} {K : ℕ}
    (legsX : ∀ e : Edge G, atVertex x e → ¬atVertex b e → s (left G e) = s (right G e))
    (legsY : ∀ e : Edge G, atVertex y e → ¬atVertex b e → s (left G e) = s (right G e))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = K ∧ F (dst G e) = K)
    {e : Edge G} (mem : e ∈ TriangleRoot.support P o) (cross : s (left G e) ≠ s (right G e)) :
    m+1 ≤ K := by
  obtain ⟨z,ze,_,moved,zK⟩ := adjacent_old_crossing_black P o white shape flat mem cross
  obtain ⟨noB,noX,noY⟩ := adjacent_high_one_no_junction_gate s xy tx ty legsX legsY cross
  have offB : z ≠ b := fun eq => noB (eq ▸ ze)
  have offX : z ≠ x := fun eq => noX (eq ▸ ze)
  have offY : z ≠ y := fun eq => noY (eq ▸ ze)
  rcases source z offB offX offY with one|two
  · have h := adjacent_repair_moved_band P o rep₁ (fun eq => moved (one.trans eq))
    omega
  · have h := adjacent_repair_moved_band P o rep₂ (fun eq => moved (two.trans eq))
    omega

#print axioms adjacent_high_one_junction_band
#print axioms adjacent_high_one_guard
end HeZhang.FacialMap.Sphere.Branch330
