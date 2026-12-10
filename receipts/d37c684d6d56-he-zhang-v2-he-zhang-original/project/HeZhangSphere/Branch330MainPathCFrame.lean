import HeZhangSphere.Branch330MainPathCRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

structure RimSide (g : Face G) (x y : Fin n) where
  edge : Edge G
  other : Face G
  ne : other ≠ g
  xOther : x ∈ other.val
  yOther : y ∈ other.val
  xEdge : atVertex x edge
  yEdge : atVertex y edge
  sidesEq : sides edge = {g,other}

def RimSide.flip {g : Face G} {x y : Fin n} (d : RimSide g x y) : RimSide g y x :=
  ⟨d.edge,d.other,d.ne,d.yOther,d.xOther,d.yEdge,d.xEdge,d.sidesEq⟩

theorem RimSide.exists {g : Face G} {x y : Fin n} (t : Touch g.val x y) :
    Nonempty (RimSide g x y) := by
  classical
  have adj := touch_adj (List.mem_toFinset.mp g.property) t
  obtain ⟨f,f',ne,xf,yf,xf',yf'⟩ := edge_faces adj
  have alt : ∃ b : Face G, b ≠ g ∧ x ∈ b.val ∧ y ∈ b.val := by
    by_cases e : f = g
    · exact ⟨f',e ▸ ne.symm,xf',yf'⟩
    · exact ⟨f,e,xf,yf⟩
  obtain ⟨b,bg,xb,yb⟩ := alt
  obtain ⟨e,xe,es⟩ := incident_dual_edge (touch_ends t).1 xb bg.symm
  obtain ⟨d,yd,ds⟩ := incident_dual_edge (touch_ends t).2 yb bg.symm
  have de := sides_injective (ds.trans es.symm)
  exact ⟨⟨e,b,bg,xb,yb,xe,de ▸ yd,es⟩⟩

theorem RimSide.selected_iff {g : Face G} {x y : Fin n} (d : RimSide g x y)
    (ne : x ≠ y) (P : Bipartition G) (r : Face G) :
    selected P r d.edge ↔ level P r x ≠ level P r y := by
  unfold selected
  rcases d.xEdge with hx|hx <;> rcases d.yEdge with hy|hy
  · exact (ne (hx.symm.trans hy)).elim
  · rw [hx,hy]
  · rw [hx,hy,ne_comm]
  · exact (ne (hx.symm.trans hy)).elim

private theorem RimSide.different {g : Face G} {x y z : Fin n}
    (a : RimSide g x y) (b : RimSide g y z)
    (xy : Touch g.val x y) (yz : Touch g.val y z) (ne : x ≠ z) :
    a.other ≠ b.other := by
  intro eq
  have t₁ := Disk.facial_induced (touch_adj (List.mem_toFinset.mp g.property) xy) a.xOther a.yOther
  have t₂ := Disk.facial_induced (touch_adj (List.mem_toFinset.mp g.property) yz)
    (show y ∈ a.other.val from eq.symm ▸ b.xOther) (show z ∈ a.other.val from eq.symm ▸ b.yOther)
  exact a.ne (shared_angle_unique ne t₁.symm t₂ xy.symm yz)

private theorem RimSide.not_C {g : Face G} {x y : Fin n} (d : RimSide g x y)
    (cc : CoversOnce C) (cC : g.val ∈ C) (xg : x ∈ g.val) : d.other.val ∉ C :=
  fun m => d.ne (Subtype.ext (common_vertex_unique (cover_separates cc) m cC d.xOther xg))

private theorem RimSide.ab {g : Face G} {x y : Fin n} (d : RimSide g x y)
    (part : (A ++ B ++ C).Perm G.faces) (cc : CoversOnce C)
    (cC : g.val ∈ C) (xg : x ∈ g.val) :
    d.other.val ∈ A ∨ d.other.val ∈ B := by
  have mem := part.mem_iff.mpr (List.mem_toFinset.mp d.other.property)
  simpa [List.mem_append, d.not_C cc cC xg] using mem

private theorem adjacent_RimSides_switch {g : Face G} {x y z : Fin n}
    (a : RimSide g x y) (b : RimSide g y z)
    (xy : Touch g.val x y) (yz : Touch g.val y z) (ne : x ≠ z)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (gC : g.val ∈ C) :
    (a.other.val ∈ A ∧ b.other.val ∈ B) ∨ (a.other.val ∈ B ∧ b.other.val ∈ A) := by
  have apart := a.different b xy yz ne
  have m₁ := a.ab part cc gC (touch_ends xy).1
  have m₂ := b.ab part cc gC (touch_ends yz).1
  rcases m₁ with aA|aB <;> rcases m₂ with bA|bB
  · exact (apart (Subtype.ext (common_vertex_unique (cover_separates ac) aA bA a.yOther b.xOther))).elim
  · exact Or.inl ⟨aA,bB⟩
  · exact Or.inr ⟨aB,bA⟩
  · exact (apart (Subtype.ext (common_vertex_unique (cover_separates bc) aB bB a.yOther b.xOther))).elim

/-- The A and B neighbors around an actual C hexagon. The two selected
ports at the middle of the high and low half-rims are B-in and A-out. -/
structure CStarFrame (P : Bipartition G) (r g : Face G)
    (A B : List (List (Fin n))) where
  rim : CStarRim P r g
  aRise : RimSide g rim.w rim.x
  bIn : RimSide g rim.x rim.u
  aDrop : RimSide g rim.u rim.z
  bDrop : RimSide g rim.z rim.v
  aOut : RimSide g rim.v rim.y
  bRise : RimSide g rim.y rim.w
  aRiseA : aRise.other.val ∈ A
  bInB : bIn.other.val ∈ B
  aDropA : aDrop.other.val ∈ A
  bDropB : bDrop.other.val ∈ B
  aOutA : aOut.other.val ∈ A
  bRiseB : bRise.other.val ∈ B

/-- Label the actual rim by the color of the edge between the first
high black and the neighboring low white. Reading the reverse rim gives
the same vertices whenever that edge originally carries A. -/
theorem CStarRim.frame {P : Bipartition G} {r g : Face G} (d : CStarRim P r g)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (gC : g.val ∈ C) : Nonempty (CStarFrame P r g A B) := by
  classical
  obtain ⟨i⟩ := RimSide.exists d.wx
  obtain ⟨j⟩ := RimSide.exists d.xu
  obtain ⟨k⟩ := RimSide.exists d.uz
  obtain ⟨l⟩ := RimSide.exists d.zv
  obtain ⟨m⟩ := RimSide.exists d.vy
  obtain ⟨n⟩ := RimSide.exists d.yw
  have nd := d.face.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp g.property)).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
  have ij := adjacent_RimSides_switch i j d.wx d.xu (by tauto) part ac bc cc gC
  have jk := adjacent_RimSides_switch j k d.xu d.uz (by tauto) part ac bc cc gC
  have kl := adjacent_RimSides_switch k l d.uz d.zv (by tauto) part ac bc cc gC
  have lm := adjacent_RimSides_switch l m d.zv d.vy (by tauto) part ac bc cc gC
  have mn := adjacent_RimSides_switch m n d.vy d.yw (fun e => (show d.w ≠ d.v by tauto) e.symm)
    part ac bc cc gC
  rcases ij with ⟨iA,jB⟩|⟨iB,jA⟩
  · obtain ⟨_,kA⟩ := jk.resolve_left (fun h => main_A_not_B part h.1 jB)
    obtain ⟨_,lB⟩ := kl.resolve_right (fun h => main_A_not_B part kA h.1)
    obtain ⟨_,mA⟩ := lm.resolve_left (fun h => main_A_not_B part h.1 lB)
    obtain ⟨_,nB⟩ := mn.resolve_right (fun h => main_A_not_B part mA h.1)
    exact ⟨⟨d,i,j,k,l,m,n,iA,jB,kA,lB,mA,nB⟩⟩
  · obtain ⟨_,kB⟩ := jk.resolve_right (fun h => main_A_not_B part jA h.1)
    obtain ⟨_,lA⟩ := kl.resolve_left (fun h => main_A_not_B part h.1 kB)
    obtain ⟨_,mB⟩ := lm.resolve_right (fun h => main_A_not_B part lA h.1)
    obtain ⟨_,nA⟩ := mn.resolve_left (fun h => main_A_not_B part h.1 mB)
    exact ⟨⟨d.flip,n.flip,m.flip,l.flip,k.flip,j.flip,i.flip,nA,mB,lA,kB,jA,iB⟩⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarRim.frame
