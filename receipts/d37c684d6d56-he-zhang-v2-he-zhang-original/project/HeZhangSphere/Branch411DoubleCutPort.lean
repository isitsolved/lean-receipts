import HeZhangSphere.Branch411DoubleCutCandidate
import HeZhangSphere.ClassPatch

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600
variable {n : ℕ} {G : Map n}

/-- Across the edge opposite the two given same-class corners.
The vertices x and y are the two incident primal triangle centers. -/
def RibbonPort (a : Face G) (x : Fin n) (b : Face G) (y : Fin n) : Prop :=
  x ∈ a.val ∧ y ∈ b.val ∧ y ∈ G.neighbors x ∧ y ∉ a.val ∧ x ∉ b.val

theorem RibbonPort.symm {a b : Face G} {x y} (h : RibbonPort a x b y) : RibbonPort b y a x :=
  ⟨h.2.1,h.1,G.symmetric _ _ h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩

theorem arrival_port (P : Bipartition G) (r : Face G)
    {a b : Face G} {x y} (f : Fan P r a x) (h : Arrival P r a x b y) : RibbonPort a x b y :=
  ⟨f.2.1,h.wedge.1,h.across,h.leftOld,h.leftNew⟩

theorem ribbonPort_same_owner {A : List (List (Fin n))} (ac : CoversOnce A)
    {a b b' : Face G} {x y y'} (ha : RibbonPort a x b y) (hb : RibbonPort a x b' y')
    (ab : b.val ∈ A) (ab' : b'.val ∈ A) : b = b' := by
  have e := next_white_unique ha.1 ha.2.2.1 hb.2.2.1 ha.2.2.2.1 hb.2.2.2.1
  exact Subtype.ext (common_vertex_unique (cover_separates ac) ab ab' ha.2.1 (e ▸ hb.2.1))

private theorem rim_idx {d : ℕ} [NeZero d] (l : List (Fin n))
    (len : l.length = d) (nd : l.Nodup) (pos : 1 < d) :
    ∃ t : ZMod d → Fin n, Function.Injective t ∧
      (∀ x, x ∈ l ↔ ∃ i, t i = x) ∧
      (∀ i, (t i,t (i+1)) ∈ darts l) ∧
      (∀ i j, Touch l (t i) (t j) ↔ j = i+1 ∨ i = j+1) ∧
      (∀ i j, (t i,t j) ∈ darts l → j = i+1) := by
  classical
  let t (i : ZMod d) := l[i.val]'(by simpa [len] using ZMod.val_lt i)
  have ti : Function.Injective t := by
    intro i j eq
    have pair := List.pairwise_iff_getElem.mp nd
    have bi := ZMod.val_lt i
    have bj := ZMod.val_lt j
    apply ZMod.val_injective
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact pair _ _ (by omega) (by omega) lt eq
    · exact pair _ _ (by omega) (by omega) lt eq.symm
  have atVal (k : ℕ) (hk : k < d) : (k : ZMod d).val = k := by simp [ZMod.val_natCast,Nat.mod_eq_of_lt hk]
  have mem (x) : x ∈ l ↔ ∃ i, t i = x := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,eq⟩
      have hb := atVal i (len ▸ hi)
      exact ⟨i,by simpa [t,hb] using eq⟩
    · rintro ⟨i,eq⟩
      exact ⟨i.val,by simpa [len] using ZMod.val_lt i,eq⟩
  have lengthD : (darts l).length = d := (darts_length l).trans len
  have idx (i : ZMod d) :
      (darts l)[i.val]'(by simpa [lengthD] using ZMod.val_lt i) = (t i,t (i+1)) := by
    have next : (i+1).val = (i.val+1)%d := by
      rw [ZMod.val_add,ZMod.val_one'' (by omega)]
    unfold t
    simp only [darts,List.getElem_zip]
    congr 1
    simp only [List.rotateLeft,show ¬l.length ≤ 1 by omega,if_false,
      Nat.mod_eq_of_lt (show 1 < l.length by omega)]
    have hb := ZMod.val_lt i
    by_cases le : i.val+1 < d
    · rw [List.getElem_append_left (by simp; omega),List.getElem_drop]
      congr 1; rw [next,Nat.mod_eq_of_lt le]; omega
    · rw [List.getElem_append_right (by simp; omega),List.getElem_take]
      congr 1
      rw [next,List.length_drop,len,show i.val+1 = d by omega,Nat.mod_self]
      omega
  have ed (i) : (t i,t (i+1)) ∈ darts l := by
    rw [List.mem_iff_getElem]
    exact ⟨i.val,by simpa [lengthD] using ZMod.val_lt i,idx i⟩
  have lookup {i j} (a : (t i,t j) ∈ darts l) : j = i+1 := by
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp a
    have kd : k < d := lengthD ▸ hk
    have eq := idx (k : ZMod d)
    have matchIndex : (darts l)[(k : ZMod d).val]'(by
        simpa [lengthD] using ZMod.val_lt (k : ZMod d)) = (darts l)[k] :=
      by simp only [atVal k kd]
    rw [matchIndex,e,Prod.mk.injEq] at eq
    rw [ti eq.1]
    exact ti eq.2
  exact ⟨t,ti,mem,ed,fun i j => ⟨fun h => h.imp lookup lookup,
    fun h => h.elim (fun e => Or.inl (e.symm ▸ ed i)) (fun e => Or.inr (e.symm ▸ ed j))⟩,fun _ _ => lookup⟩

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A)
include part

private theorem ends_when_unmatched {M : Perfect G}
    (uses : ∀ x, ColorPair B C x (M.mate x)) {a : Face G} (aA : a.val ∈ A)
    {x y} (xa : x ∈ a.val) (xy : y ∈ G.neighbors x) (miss : M.mate x ≠ y) :
    y ∈ a.val := by
  by_contra outside
  exact miss ((Disk.external_unique part uses aA xa xy outside).symm)

private theorem port_of_bc_mate {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x))
    {a b : Face G} (aA : a.val ∈ A) (bA : b.val ∈ A) {x y}
    (xa : x ∈ a.val) (yb : y ∈ b.val) (mate : M.mate x = y) :
    RibbonPort a x b y := by
  refine ⟨xa,yb,mate ▸ M.adjacent x,mate ▸ Disk.bc_exits_owner part uses aA xa,?_⟩
  exact (show M.mate y = x by rw [←mate,M.invol]) ▸ Disk.bc_exits_owner part uses bA yb

include ac

/-- The local operation on two consecutive A spokes. Two touching
spokes meet either the same opposite A face across a square, or two
opposite A faces joined across the remaining BC edge of a hexagon. -/
theorem ribbonPort_triangle (bc : CoversOnce B) (cc : CoversOnce C)
    {a b d : Face G} (aA : a.val ∈ A) (bA : b.val ∈ A) (dA : d.val ∈ A)
    {u v x y} (uv : Touch a.val u v) (left : RibbonPort a u b x) (right : RibbonPort a v d y) :
    (b = d ∧ ∃ g : Face G, g ≠ a ∧ g.val.length = 4 ∧ u ∈ g.val ∧ x ∈ g.val) ∨
      ∃ x' y', RibbonPort b x' d y' ∧ Touch b.val x x' ∧ Touch d.val y y' := by
  classical
  obtain ⟨M,uses,alt⟩ := Disk.bc_matching part ac bc cc
  have am := List.mem_toFinset.mp a.property
  have adj := touch_adj am uv
  obtain ⟨g,g',ne,ug,vg,ug',vg'⟩ := edge_faces adj
  have ga : ∃ f : Face G, f ≠ a ∧ Touch f.val u v := by
    by_cases e : g = a
    · exact ⟨g',fun h => ne (e.trans h.symm),(Disk.two_common_touch ne
        (unequal G (dartOf G adj)) ug ug' vg vg').2⟩
    · exact ⟨g,e,(Disk.two_common_touch ne (unequal G (dartOf G adj)) ug ug' vg vg').1⟩
  obtain ⟨g,ga,tg⟩ := ga
  have gm := List.mem_toFinset.mp g.property
  have gnotA : g.val ∉ A := fun mem => ga (Subtype.ext (common_vertex_unique (cover_separates ac)
    mem aA (touch_ends tg).1 left.1))
  have bcG : g.val ∈ B ++ C := by
    simpa [gnotA] using part.mem_iff.mpr gm
  have mt {z} (zg : z ∈ g.val) : Touch g.val z (M.mate z) := by
    obtain ⟨⟨i,j⟩,e,h⟩ := alt _ bcG _ zg
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact Or.inl (h ▸ e)
    · exact Or.inr (h ▸ e)
  have rim {m : ℕ} [NeZero m] (lg : g.val.length = m) (bound : 1 < m)
      {u v} (direct : (u,v) ∈ darts g.val) :
      ∃ (t : ZMod m → Fin n) (i : ZMod m), Function.Injective t ∧
        (∀ j, t j ∈ g.val) ∧ (∀ j, Touch g.val (t j) (t (j+1))) ∧
        (∀ j, M.mate (t j) = t (j+1) ∨ M.mate (t j) = t (j-1)) ∧
        t i = u ∧ t (i+1) = v := by
    obtain ⟨t,ti,mem,ed,touch,directed⟩ := rim_idx g.val lg (G.facial _ gm).1 bound
    obtain ⟨i,ei⟩ := (mem u).mp (dart_ends direct).1
    obtain ⟨j,ej⟩ := (mem v).mp (dart_ends direct).2
    have next : j = i+1 := directed i j (by simpa [ei,ej] using direct)
    have on (i) : t i ∈ g.val := (mem _).mpr ⟨i,rfl⟩
    refine ⟨t,i,ti,on,fun j => Or.inl (ed j),?_,ei,next ▸ ej⟩
    intro j
    obtain ⟨p,ep⟩ := (mem _).mp (touch_ends (mt (on j))).2
    rcases (touch j p).mp (by rw [ep]; exact mt (on j)) with e|e
    · exact Or.inl (ep.symm.trans (congrArg t e))
    · exact Or.inr (ep.symm.trans (congrArg t (eq_sub_of_add_eq e.symm)))
  have directed {u v x y} {b d : Face G} (bA : b.val ∈ A) (dA : d.val ∈ A)
      (left : RibbonPort a u b x) (right : RibbonPort a v d y)
      (e : (u,v) ∈ darts g.val) :
      (b = d ∧ g.val.length = 4 ∧ u ∈ g.val ∧ v ∈ g.val ∧ x ∈ g.val ∧ y ∈ g.val) ∨
        ∃ x' y', RibbonPort b x' d y' ∧ Touch b.val x x' ∧ Touch d.val y y' := by
    have mu : M.mate u = x := (Disk.external_unique part uses aA left.1 left.2.2.1 left.2.2.2.1).symm
    have mv : M.mate v = y := (Disk.external_unique part uses aA right.1 right.2.2.1 right.2.2.2.1).symm
    have first {m : ℕ} [NeZero m] (t : ZMod m → Fin n) (i : ZMod m)
        (mate : ∀ j, M.mate (t j) = t (j+1) ∨ M.mate (t j) = t (j-1))
        (hu : t i = u) (hv : t (i+1) = v) : t (i-1) = x ∧ t (i+2) = y := by
      have zu : M.mate (t i) = t (i-1) :=
        (mate i).resolve_left (fun h => left.2.2.2.1 (by rw [hu,mu,hv] at h; rw [h]; exact right.1))
      have zv : M.mate (t (i+1)) = t ((i+1)+1) :=
        (mate (i+1)).resolve_right (fun h => right.2.2.2.1 (by
          rw [add_sub_cancel_right,hv,mv,hu] at h
          exact h ▸ left.1))
      rw [hu,mu] at zu
      rw [hv,mv] at zv
      exact ⟨zu.symm,by simpa [add_assoc,show (1+1 : ZMod m) = 2 by ring] using zv.symm⟩
    rcases (G.facial _ gm).2 with four|six
    · obtain ⟨t,i,_,on,touch,mate,hu,hv⟩ := rim four (by decide) e
      obtain ⟨hx,hy⟩ := first t i mate hu hv
      have adj : y ∈ G.neighbors x := by
        have h := touch (i+2)
        rw [show ∀ i : ZMod 4, i+2+1 = i-1 by decide,hy,hx] at h
        exact touch_adj gm h.symm
      have mx : M.mate x = u := by rw [←mu,M.invol]
      have yb := ends_when_unmatched part uses bA left.2.1 adj (by rw [mx]; exact fun h => right.2.2.2.1 (h ▸ left.1))
      exact Or.inl ⟨Subtype.ext (common_vertex_unique (cover_separates ac) bA dA yb right.2.1),
        four, (dart_ends e).1,(dart_ends e).2,hx ▸ on _,hy ▸ on _⟩
    · obtain ⟨t,i,ti,on,touch,mate,hu,hv⟩ := rim six (by decide) e
      obtain ⟨hx,hy⟩ := first t i mate hu hv
      have mx : M.mate x = u := by rw [←mu,M.invol]
      have my : M.mate y = v := by rw [←mv,M.invol]
      have xAdj : t (i-2) ∈ G.neighbors x := by
        have h := touch (i-2)
        rw [show ∀ i : ZMod 6, i-2+1 = i-1 by decide,hx] at h
        exact touch_adj gm h.symm
      have yAdj : t (i+3) ∈ G.neighbors y := by
        have h := touch (i+2)
        rw [hy,show ∀ i : ZMod 6, i+2+1 = i+3 by decide] at h
        exact touch_adj gm h
      have xu : t (i-2) ≠ u := fun h =>
        (show ∀ i : ZMod 6, i-2 ≠ i by decide) i (ti (h.trans hu.symm))
      have yv : t (i+3) ≠ v := fun h =>
        (show ∀ i : ZMod 6, i+3 ≠ i+1 by decide) i (ti (h.trans hv.symm))
      have xb := ends_when_unmatched part uses bA left.2.1 xAdj (by rw [mx]; exact Ne.symm xu)
      have yd := ends_when_unmatched part uses dA right.2.1 yAdj (by rw [my]; exact Ne.symm yv)
      have mxy : M.mate (t (i-2)) = t (i+3) := by
        have h := mate (i-2)
        rw [show ∀ i : ZMod 6, i-2+1 = i-1 by decide,hx,
          show ∀ i : ZMod 6, i-2-1 = i+3 by decide] at h
        exact h.resolve_left (fun e => xu (by
          have eq := congrArg M.mate e
          rw [M.invol,mx] at eq
          exact eq))
      exact Or.inr ⟨_,_,port_of_bc_mate part uses bA dA xb yd mxy,
        Disk.facial_induced xAdj left.2.1 xb,Disk.facial_induced yAdj right.2.1 yd⟩
  rcases tg with gov|gov
  · rcases directed bA dA left right gov with ⟨bd,h,ug,vg,xg,yg⟩|good
    · exact Or.inl ⟨bd,g,ga,h,ug,xg⟩
    · exact Or.inr good
  · rcases directed dA bA right left gov with ⟨db,h,vg,ug,yg,xg⟩|⟨y',x',link,hy',hx'⟩
    · exact Or.inl ⟨db.symm,g,ga,h,ug,xg⟩
    · exact Or.inr ⟨x',y',link.symm,hx',hy'⟩

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.ribbonPort_triangle
