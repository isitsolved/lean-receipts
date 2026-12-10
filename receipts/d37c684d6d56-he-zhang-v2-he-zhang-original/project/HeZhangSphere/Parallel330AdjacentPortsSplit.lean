import HeZhangSphere.Parallel330AdjacentPorts
import HeZhangSphere.Branch330Split

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- Across a terminal band's incoming edge the two side faces are one
integer layer higher than the last fan and the opposite low face. -/
theorem adjacent_two_thirds_height {p t : Face G} {b w : Fin n}
    (last : LastFaceBand P o p t b w)
    (same : dist P o (corner t) = dist P o (corner p)) :
    dist P o (center b) = dist P o (corner p) + 2 ∧
    dist P o (center w) = dist P o (corner p) + 4 := by
  obtain ⟨f,_,_,bf,wf,_,_⟩ := Fold.edge_faces last.across
  have high := last.fan.2.2 f bf (fun e => last.leftOld (e ▸ wf))
  have bw := triangle_radius P o last.fan.2.1
  have bf' := triangle_radius P o bf
  have wf' := triangle_radius P o wf
  have wt := triangle_radius P o last.zq
  have white : P.part w = true := by simp [P.cross _ _ last.across,last.fan.1]
  simp [phase,last.fan.1,white] at bw bf' wf' wt
  constructor <;> omega

/-- The incoming fan and the opposite last-band face have the same
proper face color, including in the noninteger stop. -/
theorem adjacent_last_band_color {p t : Face G} {b w : Fin n}
    (last : LastFaceBand P o p t b w) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) : c p = c t := by
  obtain ⟨f,g,fg,bf,wf,bg,wg⟩ := Fold.edge_faces last.across
  have pf : c p ≠ c f := fun eq =>
    last.leftOld ((around_distinct G c proper last.fan.2.1 bf eq).symm ▸ wf)
  have pg : c p ≠ c g := fun eq =>
    last.leftOld ((around_distinct G c proper last.fan.2.1 bg eq).symm ▸ wg)
  have tf : c t ≠ c f := fun eq =>
    last.leftNew ((around_distinct G c proper last.zq wf eq).symm ▸ bf)
  have tg : c t ≠ c g := fun eq =>
    last.leftNew ((around_distinct G c proper last.zq wg eq).symm ▸ bg)
  have ne : c f ≠ c g := fun eq => fg (around_distinct G c proper bf bg eq)
  exact (by decide : ∀ a b f g : ZMod 3, a ≠ f → a ≠ g → b ≠ f → b ≠ g → f ≠ g → a = b)
    _ _ _ _ pf pg tf tg ne

theorem adjacent_two_thirds_above_root {p t : Face G} {b w : Fin n}
    (white : P.part o = true) (last : LastFaceBand P o p t b w)
    (same : dist P o (corner t) = dist P o (corner p)) :
    dist P o (center o) < dist P o (center w) := by
  obtain ⟨c,proper⟩ := face_three_color G
  have pos : 0 < dist P o (corner p) := by
    by_contra! z
    have z' : dist P o (corner p) = 0 := by omega
    have op := (triangle_corner_zero P o p).mp z'
    have ot := (triangle_corner_zero P o t).mp (same.trans z')
    have eq := around_distinct G c proper op ot (adjacent_last_band_color P o last c proper)
    exact last.leftOld (eq.symm ▸ last.zq)
  obtain ⟨a,oa⟩ := incident (G := G) o
  have oh : dist P o (center o) = 4 := by
    simp [at_incident_center P o oa oa,phase,white]
  have wh := (adjacent_two_thirds_height P o last same).2
  omega

/-- The actual high ports at a residue-two terminal belong to different
strict upper components of the face-root distance. -/
theorem adjacent_two_thirds_strict_split {p t : Face G} {b w : Fin n}
    (last : LastFaceBand P o p t b w)
    (same : dist P o (corner t) = dist P o (corner p))
    (white : P.part o = true) :
    let e := undirected (dartOf G last.across)
    ¬Via (fun z => dist P o (center w) < dist P o z)
      (corner (left G e)) (corner (right G e)) := by
  classical
  let e := undirected (dartOf G last.across)
  let H := dist P o (center w)
  let ht := dist P o
  change ¬Via (fun z => H < ht z) (corner (left G e)) (corner (right G e))
  intro path
  have root := adjacent_two_thirds_above_root P o white last same
  obtain ⟨bh,wh⟩ := adjacent_two_thirds_height P o last same
  have pm := residue P o (corner p)
  simp [phase] at pm
  have blow : ht (center b) < H := by dsimp [ht,H]; omega
  have tlow : ht (corner t) < H := by dsimp [ht,H]; omega
  obtain ⟨R,bw,hold⟩ := spoke_separator last.across (fun z => H < ht z)
    (Nat.not_lt_of_ge blow.le) (Nat.lt_irrefl _) path
  have agree {x y} (adj : y ∈ G.neighbors x) (hx : ht (center x) ≤ H) (hy : ht (center y) ≤ H) :=
    hold x y adj (Nat.not_lt_of_ge hx) (Nat.not_lt_of_ge hy)
  apply bw
  apply via_value (D := fun z => ht z < H) (L := R) _ _
    (face_spoke_low_connected P o root blow tlow) last.zq
  · intro g hg x xg y yg
    have gm := residue P o (corner g)
    simp [phase] at gm
    have small : dist P o (corner g) ≤ dist P o (corner p) := by
      change dist P o (corner g) < dist P o (center w) at hg
      omega
    have vert {v} (vg : v ∈ g.val) : ht (center v) ≤ H := by
      have rr := triangle_inequality P o (MeshStep.radius (P := P) vg)
      change dist P o (center v) ≤ dist P o (center w)
      cases cv : P.part v <;> simp [phase,cv] at rr <;> omega
    have excluded : ¬(b ∈ g.val ∧ w ∈ g.val) := by
      rintro ⟨bg,wg⟩
      have high := last.fan.2.2 g bg (fun e => last.leftOld (e ▸ wg))
      omega
    apply rim_value R g.val _ xg yg
    intro d hd
    have uv := dart_ends hd
    exact agree (dart_iff.mpr ⟨_,List.mem_toFinset.mp g.property,hd⟩) (vert uv.1) (vert uv.2) (by
      rintro (⟨a,c⟩|⟨a,c⟩)
      · exact excluded ⟨a ▸ uv.1,c ▸ uv.2⟩
      · exact excluded ⟨c ▸ uv.2,a ▸ uv.1⟩)
  · intro x y adj hx hy
    apply agree adj hx.le hy.le
    rintro (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact Nat.lt_irrefl _ hy
    · exact Nat.lt_irrefl _ hx

/-- The same separation with the two upper corners supplied in either
order by a port construction. -/
theorem adjacent_two_thirds_ports_split {p t i j : Face G} {b w : Fin n}
    (last : LastFaceBand P o p t b w)
    (same : dist P o (corner t) = dist P o (corner p))
    (white : P.part o = true)
    (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val) (bj : b ∈ j.val) (wj : w ∈ j.val) :
    ¬Via (fun z => dist P o (center w) < dist P o z) (corner i) (corner j) := by
  let e := undirected (dartOf G last.across)
  have pair : e.val.val = edge b w := edge_pair _
  have both {f : Face G} (mem : f ∈ sides e) : b ∈ f.val ∧ w ∈ f.val := by
    obtain ⟨u,v⟩ := side_contains mem
    unfold src at u; unfold dst at v
    rw [pair] at u v; unfold edge at u v; split at u <;> simp_all
  have occurs {f : Face G} (mem : f ∈ sides e) : f = i ∨ f = j := by
    obtain ⟨bf,wf⟩ := both mem
    rcases Fold.triangle_faces last.fan.2.1 bi bj (fun eq => last.leftOld (eq.symm ▸ wi))
        (fun eq => last.leftOld (eq.symm ▸ wj)) ij bf with k|k|k
    · exact False.elim (last.leftOld (k ▸ wf))
    · exact Or.inl k
    · exact Or.inr k
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have sep := adjacent_two_thirds_strict_split P o last same white
  change ¬Via _ (corner (left G e)) (corner (right G e)) at sep
  intro path
  rcases occurs (f := left G e) (by simp [sides]) with l|l <;>
    rcases occurs (f := right G e) (by simp [sides]) with k|k
  · exact ne (l.trans k.symm)
  · rw [l,k] at sep
    exact sep path
  · rw [l,k] at sep
    exact sep (via_symm path)
  · exact ne (l.trans k.symm)

/-- Each center switched by the successive inward splices belongs to
the strict upper component of the first port. -/
inductive FaceStrandSwitches (H : ℕ) (q : Face G) : Face G → Prop where
  | peak {p} : Via (fun z => H < dist P o z) (corner q) (corner p) →
      flatFace P o p → FaceStrandSwitches H q p
  | extend {p p' t : Face G} {b w : Fin n} :
      Via (fun z => H < dist P o z) (corner q) (corner p) →
      Via (fun z => H < dist P o z) (corner q) (center b) →
      Via (fun z => H < dist P o z) (corner q) (center w) →
      FaceInward P o p p' b w → FaceStrandSwitches H q t →
      FaceStrandSwitches H q t

theorem face_inward_upper_paths {H : ℕ} {q p : Face G} {b w : Fin n}
    (high : H < dist P o (corner q)) (step : FaceInward P o q p b w) :
    Via (fun z => H < dist P o z) (corner q) (center b) ∧
    Via (fun z => H < dist P o z) (corner q) (center w) ∧
    Via (fun z => H < dist P o z) (corner q) (corner p) := by
  have wb := triangle_radius P o step.target
  have rise := step.rise
  have below := step.whiteLow
  simp [phase,step.white] at wb
  have wh : H < dist P o (center w) := by omega
  have bh := high.trans step.start.high
  have ph : H < dist P o (corner p) := by omega
  exact ⟨⟨high,.single ⟨.out step.start.onFace,high,bh⟩⟩,
    ⟨high,(Relation.ReflTransGen.single ⟨Spoke.out step.start.onFace,high,bh⟩).tail
      ⟨.across step.across,bh,wh⟩⟩,
    ⟨high,((Relation.ReflTransGen.single ⟨Spoke.out step.start.onFace,high,bh⟩).tail
      ⟨Spoke.across step.across,bh,wh⟩).tail ⟨.back step.target,wh,ph⟩⟩⟩

theorem face_strand_switches_above {H : ℕ} {q p : Face G}
    (high : H < dist P o (corner q)) (arm : FaceStrand P o q p) :
    FaceStrandSwitches P o H q p := by
  have trace {g p : Face G} (path : FaceStrand P o g p)
      (inPart : Via (fun z => H < dist P o z) (corner q) (corner g)) :
      FaceStrandSwitches P o H q p := by
    induction path with
    | peak flat => exact .peak inPart flat
    | @extend g d t b w step _ ih =>
      have high' : H < dist P o (corner g) := (via_symm inPart).1
      obtain ⟨rb,rw,rg⟩ := face_inward_upper_paths P o high' step
      exact .extend inPart ⟨inPart.1,inPart.2.trans rb.2⟩ ⟨inPart.1,inPart.2.trans rw.2⟩
        step (ih ⟨inPart.1,inPart.2.trans rg.2⟩)
  exact trace arm ⟨high,.refl⟩

#print axioms adjacent_two_thirds_height
#print axioms adjacent_last_band_color
#print axioms adjacent_two_thirds_above_root
#print axioms adjacent_two_thirds_strict_split
#print axioms adjacent_two_thirds_ports_split
#print axioms face_strand_switches_above
end HeZhang.FacialMap.Sphere.Branch330
