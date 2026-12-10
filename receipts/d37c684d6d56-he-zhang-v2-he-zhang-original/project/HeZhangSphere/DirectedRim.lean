import HeZhangSphere.DualRimConnected
import HeZhangSphere.LayerFlow
import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

abbrev Mixed (R : Fin n → Bool) := ↥(mixedFaces G R)

private theorem outgoing_mixed {R : Fin n → Bool} (d : Gate G R) :
    faceOf G d.val ∈ mixedFaces G R :=
  mixed_iff_exit.mpr ⟨d.val.val,(faceOf_eq G).mp rfl,mem_crossings.mp d.property⟩

private def reversed_gate {R : Fin n → Bool} (d : Gate G R) : Gate G (fun x => !R x) :=
  ⟨reverseDart G d.val,mem_crossings.mpr
    ⟨by change (!R d.val.val.2) = true; rw [(mem_crossings.mp d.property).2]; rfl,
     by change (!R d.val.val.1) = false; rw [(mem_crossings.mp d.property).1]; rfl⟩⟩

private theorem incoming_mixed {R : Fin n → Bool} (d : Gate G R) :
    faceOf G (reverseDart G d.val) ∈ mixedFaces G R :=
  (reverse_mixed R).symm ▸ outgoing_mixed (reversed_gate d)

private def outgoing {R : Fin n → Bool} (d : Gate G R) : Mixed (G := G) R :=
  ⟨faceOf G d.val,outgoing_mixed d⟩

private def incoming {R : Fin n → Bool} (d : Gate G R) : Mixed (G := G) R :=
  ⟨faceOf G (reverseDart G d.val),incoming_mixed d⟩

private theorem outgoing_inj {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R) : Function.Injective (outgoing (G := G) (R := R)) := by
  intro d e eq
  have same : faceOf G d.val = faceOf G e.val := congrArg Subtype.val eq
  have dm : d.val.val ∈ darts (faceOf G d.val).val := (faceOf_eq G).mp rfl
  have em : e.val.val ∈ darts (faceOf G d.val).val := (faceOf_eq G).mp same.symm
  exact Subtype.ext (Subtype.ext (unique_exit count dm em (x_in d) (y_out d) (x_in e) (y_out e)))

private theorem incoming_inj {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R) : Function.Injective (incoming (G := G) (R := R)) := by
  intro d e eq
  have same : outgoing (reversed_gate d) = outgoing (reversed_gate e) :=
    Subtype.ext (congrArg (fun f : Mixed (G := G) R => f.val) eq)
  have cnt : (mixedFaces G (fun x => !R x)).card = boundaryLength (G := G) (fun x => !R x) := by
    rw [reverse_mixed,reverse_boundary,count]
  have h := congrArg Subtype.val (outgoing_inj cnt same)
  have rb : reverseDart G (reverseDart G d.val) = reverseDart G (reverseDart G e.val) :=
    congrArg (reverseDart G) h
  exact Subtype.ext (by simpa using rb)

noncomputable def rimPermutation {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R) : Equiv.Perm (Mixed (G := G) R) :=
  let same : Fintype.card (Gate G R) = Fintype.card (Mixed (G := G) R) := by
    rw [Fintype.card_coe,Fintype.card_coe,count]; rfl
  let O := Equiv.ofBijective outgoing ((Fintype.bijective_iff_injective_and_card _).mpr ⟨outgoing_inj count,same⟩)
  let I := Equiv.ofBijective incoming ((Fintype.bijective_iff_injective_and_card _).mpr ⟨incoming_inj count,same⟩)
  O.symm.trans I

private theorem rimPermutation_on_gate {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R) (d : Gate G R) :
    rimPermutation count (outgoing d) = incoming d := by
  let O : Gate G R ≃ Mixed (G := G) R := Equiv.ofBijective outgoing
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨outgoing_inj count,by rw [Fintype.card_coe,Fintype.card_coe,count]; rfl⟩)
  have eq : O.symm (outgoing d) = d := O.symm_apply_apply d
  change incoming (O.symm (outgoing d)) = incoming d
  rw [eq]

private theorem dart_dual_direction (P : Bipartition G) (q : Dart G)
    (bv : P.part q.val.1 = false) :
    tail P (undirected q) = faceOf G q ∧
      head P (undirected q) = faceOf G (reverseDart G q) := by
  have adj := adjacent G q
  have white : P.part q.val.2 = true := by rw [P.cross _ _ adj,bv]; rfl
  obtain ⟨e,rfl⟩ := (orientations G).surjective q
  cases e with
  | inl e =>
    change P.part e.val.val.1 = false at bv
    have h : undirected e.val = e := by simp [undirected,e.property]
    change tail P (undirected e.val) = _ ∧ head P (undirected e.val) = _
    simp [h,tail,head,src,left,right,bv,orientations]
  | inr e =>
    change P.part e.val.val.1 = true at white
    have h : undirected (reverseDart G e.val) = e := by
      have ne : ¬ (reverseDart G e.val).val.1 < (reverseDart G e.val).val.2 := not_lt_of_gt e.property
      simp [undirected,ne]
    change tail P (undirected (reverseDart G e.val)) = _ ∧
      head P (undirected (reverseDart G e.val)) = _
    simp [h,tail,head,src,left,right,white,orientations]

private theorem gate_direction {R : Fin n → Bool} (P : Bipartition G)
    (black : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false) (d : Gate G R) :
    tail P (undirected d.val) = (outgoing d).val ∧
      head P (undirected d.val) = (incoming d).val :=
  dart_dual_direction P d.val (black _ d.property)

/-- In the black-to-white orientation, stepping along the directed rim
moves from the tail to the head of each actual crossing edge. -/
theorem rimPermutation_edge {R : Fin n → Bool} (P : Bipartition G)
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (black : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false) :
    ∀ f : Mixed (G := G) R, ∃ e ∈ gateEdges G R,
      tail P e = f.val ∧ head P e = (rimPermutation count f).val := by
  intro f
  have onto := ((Fintype.bijective_iff_injective_and_card outgoing).mpr
    ⟨outgoing_inj count,by rw [Fintype.card_coe,Fintype.card_coe,count]; rfl⟩).2
  obtain ⟨d,rfl⟩ := onto f
  rw [rimPermutation_on_gate]
  exact ⟨undirected d.val,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩,gate_direction P black d⟩

/-- The permutation of mixed faces has one orbit whenever both primal
shores are connected. -/
theorem rimPermutation_single_cycle {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (ct : (shoreGraph G R).Preconnected) (cf : (shoreGraph G (fun x => !R x)).Preconnected) :
    (rimPermutation count).IsCycleOn Set.univ := by
  classical
  let p := rimPermutation count
  have bijOn : Set.BijOn p Set.univ Set.univ :=
    ⟨fun _ _ => Set.mem_univ _, fun _ _ _ _ eq => p.injective eq,
      fun y _ => ⟨p.symm y,Set.mem_univ _,p.apply_symm_apply y⟩⟩
  refine ⟨bijOn,?_⟩
  intro a _ b _
  have onto := ((Fintype.bijective_iff_injective_and_card outgoing).mpr
    ⟨outgoing_inj count,by rw [Fintype.card_coe,Fintype.card_coe,count]; rfl⟩).2
  obtain ⟨ad,ae⟩ := onto a
  obtain ⟨bd,be⟩ := onto b
  let e := undirected ad.val
  have eg : e ∈ gateEdges G R := Finset.mem_image.mpr ⟨ad,Finset.mem_univ _,rfl⟩
  have dark (v : Edge G) : left G v ≠ right G v := by
    obtain ⟨color,proper⟩ := face_three_color G
    exact fun h => proper v (congrArg color h)
  have step {u v : Face G} (adj : RimAdjacent R u v)
      (um : u ∈ mixedFaces G R) (vm : v ∈ mixedFaces G R) :
      p.SameCycle ⟨u,um⟩ ⟨v,vm⟩ := by
    obtain ⟨w,wg,ends⟩ := adj
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp wg
    have forward : p.SameCycle (outgoing g) (incoming g) :=
      ⟨1,by simpa only [zpow_one] using rimPermutation_on_gate count g⟩
    have sidesEq : sides (undirected g.val) = {u,v} := by
      rcases ends with ⟨l,r⟩|⟨l,r⟩
      · simp [sides,l,r]
      · simp [sides,l,r,Finset.pair_comm]
    have unique : u ≠ v := by
      rcases ends with ⟨l,r⟩|⟨l,r⟩
      · exact fun h => dark _ (l.trans (h.trans r.symm))
      · exact fun h => dark _ (l.trans (h.symm.trans r.symm))
    have out : (outgoing g).val = u ∨ (outgoing g).val = v := by
      have h : (outgoing g).val ∈ sides (undirected g.val) := by rw [dart_sides]; simp [outgoing]
      simpa [sidesEq] using h
    have inc : (incoming g).val = u ∨ (incoming g).val = v := by
      have h : (incoming g).val ∈ sides (undirected g.val) := by rw [dart_sides]; simp [incoming]
      simpa [sidesEq] using h
    have neq : (outgoing g).val ≠ (incoming g).val := by
      intro h
      have disappear : (sides (undirected g.val)).card = 1 := by
        rw [dart_sides]
        change faceOf G g.val = faceOf G (reverseDart G g.val) at h
        rw [h]
        simp
      rw [sidesEq] at disappear
      simp [unique] at disappear
    rcases out with ol|or' <;> rcases inc with il|ir
    · exact False.elim (neq (ol.trans il.symm))
    · exact (Subtype.ext ol : outgoing g = ⟨u,um⟩) ▸
        (Subtype.ext ir : incoming g = ⟨v,vm⟩) ▸ forward
    · exact (Subtype.ext or' : outgoing g = ⟨v,vm⟩) ▸
        (Subtype.ext il : incoming g = ⟨u,um⟩) ▸ forward.symm
    · exact False.elim (neq (or'.trans ir.symm))
  have into : left G e ∈ mixedFaces G R := side_mixed eg (by simp [sides])
  have along {u} (path : Reach (RimAdjacent R) [] (left G e) u) (um : u ∈ mixedFaces G R) :
      p.SameCycle ⟨left G e,into⟩ ⟨u,um⟩ := by
    induction path with
    | start => exact Equiv.Perm.SameCycle.rfl
    | @step u v reach adj _ ih =>
      obtain ⟨w,wg,⟨l,r⟩|⟨l,r⟩⟩ := adj
      · have ui : u ∈ mixedFaces G R := side_mixed wg (by simp [sides,l])
        exact (ih ui).trans (step ⟨w,wg,Or.inl ⟨l,r⟩⟩ ui um)
      · have ui : u ∈ mixedFaces G R := side_mixed wg (by simp [sides,r])
        exact (ih ui).trans (step ⟨w,wg,Or.inr ⟨l,r⟩⟩ ui um)
  have fromGate (g : Gate G R) :
      p.SameCycle ⟨left G e,into⟩ (outgoing g) := by
    have w : undirected g.val ∈ gateEdges G R := Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩
    have paths := dual_rim_connected R ct cf eg _ w
    have hit : (outgoing g).val ∈ sides (undirected g.val) := by rw [dart_sides]; simp [outgoing]
    rcases Finset.mem_insert.mp hit with l|r
    · have path := l.symm ▸ paths.1
      exact along path (outgoing g).property
    · have path := (Finset.mem_singleton.mp r).symm ▸ paths.2
      exact along path (outgoing g).property
  rw [←ae,←be]
  exact (fromGate ad).symm.trans (fromGate bd)

/-- An actual facial labeling that advances by one in the black-to-white
dual orientation. It is obtained by integrating the cubic circulation
over the spherical dual. -/
theorem oriented_face_colors (P : Bipartition G) :
    ∃ c : Face G → ZMod 3, ∀ e : Edge G, c (head P e) = c (tail P e) + 1 := by
  have closed := cubic_closed G P
  rw [← dual_exactness] at closed
  obtain ⟨c,h⟩ := closed
  refine ⟨c,fun e => ?_⟩
  have eq := congrFun h e
  rw [incidence_apply] at eq
  change c (left G e) - c (right G e) = if P.part (src G e) then 1 else -1 at eq
  cases b : P.part (src G e) with
  | false =>
    simp only [tail,head,b,Bool.false_eq_true,if_false]
    simp only [b,Bool.false_eq_true,if_false] at eq
    linear_combination -eq
  | true =>
    simp only [tail,head,b,if_true]
    simp only [b,if_true] at eq
    linear_combination eq

/-- On a monochromatic cut, the number of directed steps between two
mixed faces is divisible by three exactly when the faces have the same color. -/
theorem rim_steps_color {R : Fin n → Bool} (P : Bipartition G)
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (black : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false)
    (c : Face G → ZMod 3) (advance : ∀ e : Edge G, c (head P e) = c (tail P e) + 1)
    (a : Mixed (G := G) R) (k : ℕ) :
    c (((rimPermutation count)^k) a).val = c a.val + (k : ZMod 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Nat.cast_succ,←add_assoc,←ih]
    obtain ⟨e,_,l,r⟩ := rimPermutation_edge P count black (((rimPermutation count)^k) a)
    rw [←l,←r,advance]

/-- On a monochromatic nine-edge bond, distinct rim faces of the same
color bound a three-edge directed arc in one direction. -/
theorem nine_rim_three_step {R : Fin n → Bool} (P : Bipartition G)
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    (nine : boundaryLength (G := G) R = 9)
    (ct : (shoreGraph G R).Preconnected) (cf : (shoreGraph G (fun x => !R x)).Preconnected)
    (black : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false)
    (c : Face G → ZMod 3) (advance : ∀ e : Edge G, c (head P e) = c (tail P e) + 1)
    {a b : Mixed (G := G) R} (ne : a ≠ b) (same : c a.val = c b.val) :
    ((rimPermutation count)^3) a = b ∨ ((rimPermutation count)^3) b = a := by
  classical
  let p := rimPermutation count
  let s : Finset (Mixed (G := G) R) := Finset.univ
  have live (f : Mixed (G := G) R) : f ∈ s := Finset.mem_univ _
  have cyc : p.IsCycleOn ↑s := by
    simpa only [s,Finset.coe_univ] using rimPermutation_single_cycle count ct cf
  have card : s.card = 9 := by simp only [s,Finset.card_univ,Fintype.card_coe,count,nine]
  obtain ⟨k,hk,hp⟩ := cyc.exists_pow_eq (live a) (live b)
  have eq := rim_steps_color P count black c advance a k
  change c ((p^k) a).val = _ at eq
  rw [hp,←same,eq_comm,add_eq_left] at eq
  have mod := (ZMod.natCast_zmod_eq_zero_iff_dvd k 3).mp eq
  have nonzero : k ≠ 0 := fun e => ne (by simpa [e] using hp)
  have choose : k = 3 ∨ k = 6 := by rw [card] at hk; omega
  rcases choose with rfl|rfl
  · exact Or.inl hp
  · have period := cyc.pow_card_apply (live a)
    rw [card] at period
    right
    rw [←hp,←Equiv.Perm.mul_apply,←pow_add]
    exact period

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.rimPermutation_edge
#print axioms HeZhang.FacialMap.Sphere.Disk.rimPermutation_single_cycle
#print axioms HeZhang.FacialMap.Sphere.Disk.oriented_face_colors
#print axioms HeZhang.FacialMap.Sphere.Disk.rim_steps_color
#print axioms HeZhang.FacialMap.Sphere.Disk.nine_rim_three_step
