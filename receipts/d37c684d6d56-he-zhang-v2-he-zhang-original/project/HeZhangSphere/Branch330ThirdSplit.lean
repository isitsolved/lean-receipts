import HeZhangSphere.Branch330Split

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Both side neighbors are strictly above the one-third saddle. -/
theorem third_side_high {q b} (h : Third P r q b) {x} (tx : Touch q.val b x) :
    height P r (center b) = height P r (corner q)+2 ∧
    height P r (center x) = height P r (corner q)+4 := by
  have ax := touch_adj (List.mem_toFinset.mp q.property) tx
  have xx := h.rise x tx
  have bb := white_high_black_high P r ax h.black xx h.incident (touch_ends tx).2
  have br := height_of_radius P r h.incident
  have xr := height_of_radius P r (touch_ends tx).2
  have white : P.part x = true := by simp [P.cross _ _ ax,h.black]
  simp [phase,h.black,white] at br xr
  omega

/-- A strict upper path cannot join the two white neighbors of a one-third
saddle. Close a strictly low path between the sides of the first spoke,
then propagate its parity label along any alleged upstairs return. -/
theorem third_split {q b} (h : Third P r q b) {x y} (tx : Touch q.val b x) (ty : Touch q.val b y)
    (xy : x ≠ y) : ¬Via (fun z => height P r (center b) < height P r z) (center x) (center y) := by
  let H := height P r (center b)
  let ht := height P r
  have bx := touch_adj (List.mem_toFinset.mp q.property) tx
  have by' := touch_adj (List.mem_toFinset.mp q.property) ty
  let e := undirected (dartOf G bx)
  have pair : e.val.val = edge b x := edge_pair _
  have low {g : Face G} (side : g ∈ sides e) : ht (corner g) < H := by
    obtain ⟨i,j⟩ := side_contains side
    unfold src at i; unfold dst at j
    rw [pair] at i j; unfold edge at i j
    have bg : b ∈ g.val := by split at i <;> simp_all
    have f := h.flat g bg
    have hh := (third_side_high P r h tx).1
    dsimp [ht,H]; omega
  have highX := third_side_high P r h tx
  have highY := third_side_high P r h ty
  have aboveX : H < ht (center x) := by dsimp [H,ht]; omega
  have aboveY : H < ht (center y) := by dsimp [H,ht]; omega
  obtain ⟨R,jump,hold⟩ := spoke_separator bx (fun z => ht z < H) (Nat.lt_irrefl _) (Nat.not_lt_of_ge aboveX.le)
    (spoke_low_connected P r (low (g := left G e) (by simp [sides])) (low (g := right G e) (by simp [sides])))
  have byeq : R b = R y := hold _ _ by' (Nat.lt_irrefl _) (Nat.not_lt_of_ge aboveY.le)
    (by rintro (⟨_,yx⟩|⟨_,yb⟩); exact xy yx.symm; exact (G.simple b).2 (yb ▸ by'))
  intro path
  apply jump
  apply byeq.trans
  symm
  apply via_value (D := fun z => H < ht z) (L := R) _ _ path (show Foot (center y) y from rfl)
  · intro g hg l lg m mg
    have qm := height_mod P r (corner q)
    have gm := height_mod P r (corner g)
    simp [phase] at qm gm
    have limit : height P r (corner q)+6 ≤ height P r (corner g) := by
      change height P r (center b) < height P r (corner g) at hg; omega
    have rim {v} (vg : v ∈ g.val) : ¬ht (center v) < H := by
      have rad := height_of_radius P r vg
      change ¬ height P r (center v) < height P r (center b)
      cases col : P.part v <;> simp [phase,col] at rad <;> omega
    have noB : b ∉ g.val := by intro bg; have := h.flat g bg; omega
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

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.third_split
