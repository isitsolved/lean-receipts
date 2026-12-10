import HeZhangSphere.Parallel330AdjacentPortsSplit

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- Radius-one-terminal separation for the triangle source. The two
actual upper entrance faces cannot communicate above the black stop. -/
theorem adjacent_one_third_ports_split (white : P.part o = true)
    {q g₁ g₂ : Face G} {b x y : Fin n} (black : P.part b = false)
    (pos : 0 < dist P o (corner q))
    (flat : ∀ g : Face G, b ∈ g.val → dist P o (corner g) = dist P o (corner q))
    (tx : Touch q.val b x) (ty : Touch q.val b y) (xy : x ≠ y)
    (xg : x ∈ g₁.val) (yg : y ∈ g₂.val)
    (h₁ : dist P o (corner g₁) = dist P o (corner q) + 6)
    (h₂ : dist P o (corner g₂) = dist P o (corner q) + 6) :
    ¬Via (fun z => dist P o (center b) < dist P o z) (corner g₁) (corner g₂) := by
  let H := dist P o (center b)
  let ht := dist P o
  let D := fun z => H < ht z
  have bx := touch_adj (List.mem_toFinset.mp q.property) tx
  have by' := touch_adj (List.mem_toFinset.mp q.property) ty
  have wx : P.part x = true := by simp [P.cross _ _ bx,black]
  have wy : P.part y = true := by simp [P.cross _ _ by',black]
  have hx : ht (center x) = ht (corner q) + 4 := by
    have a := triangle_radius P o (Fold.touch_ends tx).2
    have d := triangle_radius P o xg
    simp [phase,wx,h₁] at a d
    dsimp [ht]
    omega
  have hy : ht (center y) = ht (corner q) + 4 := by
    have a := triangle_radius P o (Fold.touch_ends ty).2
    have d := triangle_radius P o yg
    simp [phase,wy,h₂] at a d
    dsimp [ht]
    omega
  have bh : H = ht (corner q) + 2 := by
    have a := triangle_radius P o (Fold.touch_ends tx).1
    have d := triangle_gap P o bx black
    simp [phase,black] at a
    dsimp [ht,H] at *
    omega
  have aboveX : D (center x) := by dsimp [D]; omega
  have aboveY : D (center y) := by dsimp [D]; omega
  have hg₁ : D (corner g₁) := by dsimp [D,ht] at *; omega
  have hg₂ : D (corner g₂) := by dsimp [D,ht] at *; omega
  have root : ht (center o) < H := by
    obtain ⟨a,oa⟩ := incident (G := G) o
    have oh : ht (center o) = 4 := by simp [ht,at_incident_center P o oa oa,phase,white]
    have mod := residue P o (corner q)
    dsimp [ht] at *
    simp [phase] at mod
    omega
  let e := undirected (dartOf G bx)
  have pair : e.val.val = edge b x := edge_pair _
  have low {g : Face G} (side : g ∈ sides e) : ht (corner g) < H := by
    obtain ⟨l,r⟩ := side_contains side
    unfold src at l; unfold dst at r
    rw [pair] at l r; unfold edge at l r
    have bg : b ∈ g.val := by split at l <;> simp_all
    have eq := flat g bg
    dsimp [ht] at *
    omega
  obtain ⟨R,jump,hold⟩ := spoke_separator bx (fun z => ht z < H) (Nat.lt_irrefl _)
    (Nat.not_lt_of_ge aboveX.le)
    (face_spoke_low_connected P o root (low (g := left G e) (by simp [sides]))
       (low (g := right G e) (by simp [sides])))
  have byeq : R b = R y := hold _ _ by' (Nat.lt_irrefl _) (Nat.not_lt_of_ge aboveY.le)
    (by rintro (⟨_,yx⟩|⟨_,yb⟩); exact xy yx.symm; exact (G.simple b).2 (yb ▸ by'))
  intro path
  have joined : Via D (center x) (center y) :=
    ⟨aboveX,((Relation.ReflTransGen.single ⟨Spoke.back xg,aboveX,hg₁⟩).trans path.2).tail
       ⟨.out yg,hg₂,aboveY⟩⟩
  apply jump
  apply byeq.trans
  symm
  apply via_value (D := D) (L := R) _ _ joined
    (show Foot (center y) y from rfl)
  · intro g hg l lg m mg
    have qm := residue P o (corner q)
    have gm := residue P o (corner g)
    simp [phase] at qm gm
    have limit : ht (corner q)+6 ≤ ht (corner g) := by
      dsimp [D,ht] at hg ⊢
      dsimp [ht] at bh
      omega
    have rim {v} (vg : v ∈ g.val) : ¬ht (center v) < H := by
      have rad := triangle_radius P o vg
      dsimp [ht] at *
      cases col : P.part v <;> simp [phase,col] at rad <;> omega
    have noB : b ∉ g.val := by intro bg; have := flat g bg; dsimp [ht] at limit; omega
    apply rim_value R g.val _ lg mg
    intro d hd
    obtain ⟨s,t⟩ := dart_ends hd
    exact hold _ _ (dart_iff.mpr ⟨_,List.mem_toFinset.mp g.property,hd⟩) (rim s) (rim t) (by
      rintro (⟨eq,_⟩|⟨_,eq⟩)
      · exact noB (eq ▸ s)
      · exact noB (eq ▸ t))
  · intro l m adj hl hm
    apply hold _ _ adj (Nat.not_lt_of_ge hl.le) (Nat.not_lt_of_ge hm.le)
    rintro (⟨rfl,_⟩|⟨_,rfl⟩)
    · exact Nat.lt_irrefl _ hl
    · exact Nat.lt_irrefl _ hm

#print axioms adjacent_one_third_ports_split
end HeZhang.FacialMap.Sphere.Branch330
