import HeZhangSphere.Branch600Support

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ}

noncomputable def corrected (f : Fin n → ℚ) (v : Fin n) : Nat :=
  if f v = initial P r v then level P r v else level P r v - 1

theorem corrected_le (v : Fin n) : corrected P r f v ≤ level P r v := by
  unfold corrected; split <;> omega

theorem LayerRepair.cast_corrected (rep : LayerRepair P r f p) (v : Fin n) :
    (corrected P r f v : ℚ) = f v := by
  unfold corrected
  split
  · rename_i h; exact h.symm
  · rename_i h
    obtain ⟨origin,all⟩ := rep.history
    obtain ⟨s,q,t,b,w,tr,mv,bw,fb,fw⟩ := all v h
    obtain ⟨z,_,lt⟩ := lower_incident_center P r (tr.not_root P r)
    have hm := height_mod P r (corner q)
    simp only [phase] at hm
    have band := mv.band P r
    have pos : 0 < height P r (corner q)/6 := by omega
    rcases bw with rfl|rfl
    · rw [Nat.cast_sub (by omega : 1 ≤ level P r v),fb]; rfl
    · rw [Nat.cast_sub (by omega : 1 ≤ level P r v),fw]; rfl

theorem LayerRepair.small_corner (rep : LayerRepair P r f p) {s k}
    (cut : BoundaryAt s (corrected P r f) k) {g : Face G} (low : height P r (corner g) ≤ 6*k) :
    s g = s r := by
  by_cases gr : g = r
  · rw [gr]
  obtain ⟨v,vg,lt⟩ := lower_incident_center P r gr
  have small : height P r (center v) < 6*k := by omega
  have pure := short_path_root_side_of_low P r (s := s) (k := k)
    (fun x le _ xf => strict_off_level cut (lt_of_le_of_lt (corrected_le P r x) le).ne xf)
    (height_path P r (center v)) small
  exact pure g vg

theorem LayerRepair.low_incident_root (rep : LayerRepair P r f p) {s k}
    (cut : BoundaryAt s (corrected P r f) k) {v : Fin n} (low : corrected P r f v < k) :
    Strict s (s r) v := by
  by_cases old : level P r v < k
  · apply short_path_root_side_of_low P r (s := s) (k := k) (a := center v)
      (fun x le _ xf => strict_off_level cut (lt_of_le_of_lt (corrected_le P r x) le).ne xf)
      (height_path P r (center v))
    unfold level at old; omega
  have diff : f v ≠ initial P r v := by
    intro h; simp [corrected,h] at low; omega
  have atK : level P r v = k := by
    simp [corrected,diff] at low; omega
  obtain ⟨origin,history⟩ := rep.history
  obtain ⟨_,q,t,b,w,_,mv,bw,_,_⟩ := history v diff
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces mv.across
  have band := mv.band P r
  have eq := wedge_corners P r mv.start bg
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  rcases bw with rfl|rfl
  · have root := rep.small_corner P r cut (g := g) (by omega)
    exact root ▸ strict_off_level cut low.ne (f := g) bg
  · have root := rep.small_corner P r cut (g := g) (by omega)
    exact root ▸ strict_off_level cut low.ne (f := g) wg

theorem LayerRepair.monotone (rep : LayerRepair P r f p) {x y} (adj : y ∈ G.neighbors x)
    (black : P.part x = false) : corrected P r f y ≤ corrected P r f x := by
  let d := dartOf G adj
  obtain ⟨e,eq⟩ := (orientations G).surjective d
  have nn (e) : 0 ≤ load P f e := by rcases rep.binary e with h|h <;> simp [h]
  suffices h : (corrected P r f y : ℚ) ≤ (corrected P r f x : ℚ) by exact_mod_cast h
  rw [rep.cast_corrected,rep.cast_corrected]
  cases e with
  | inl e =>
    have a := congrArg (fun z : Dart G => z.val.1) eq
    have b := congrArg (fun z : Dart G => z.val.2) eq
    change src G e = x at a; change dst G e = y at b
    simpa [load,a,b,black] using nn e
  | inr e =>
    have a := congrArg (fun z : Dart G => z.val.1) eq
    have b := congrArg (fun z : Dart G => z.val.2) eq
    change dst G e = x at a; change src G e = y at b
    simpa [load,a,b,P.cross _ _ adj,black] using nn e

structure BalancedLevel (s : Face G → Bool) (f : Fin n → ℚ) (x y : Fin n) (k : Nat) : Prop where
  yes : ∃ g, s g = true
  no : ∃ g, s g = false
  connYes : ConnectedSide (fun g => s g = true)
  connNo : ConnectedSide (fun g => s g = false)
  sealed : ∀ e ∈ supp P (anchoredPotential P f x y), s (left G e) = s (right G e)
  cut : BoundaryAt s (corrected P r f) k
  zero : ∀ b, charge P s b = 0

theorem Anchored.failure_level {x y} (a : Anchored P r p f x y)
    (failure : ¬forcing G (primalEdges G (supp P (anchoredPotential P f x y)))) :
    ∃ s k, BalancedLevel P r s f x y k := by
  classical
  let F := anchoredPotential P f x y
  have grow (e) : load P f e ≤ load P F e := by
    simp only [F,anchoredPotential,anchor_load]; split_ifs <;> linarith
  obtain ⟨s,hi,lo,ct,cf,closed,zero⟩ := balanced_cut_of_not_forcing P _ failure
  have sealed := constant_on_support P F (a.positive P r) s (fun e pos =>
    closed e ((primalEdges_mem G).mpr (Finset.mem_filter.mpr ⟨by simp,pos⟩)))
  have safe (e) (he : e ∈ supp P F) : s (left G e) = s (right G e) := by
    have v := sealed e (Finset.mem_filter.mp he).2
    cases h : P.part (src G e) <;> simp [tail,head,h] at v <;> tauto
  have flat (e) (d : s (left G e) ≠ s (right G e)) : f (src G e) = f (dst G e) := by
    have nz : ¬0 < load P f e := fun pos => d (safe e (Finset.mem_filter.mpr ⟨by simp,pos.trans_le (grow e)⟩))
    have z : load P f e = 0 := (a.layers.binary e).resolve_right (by intro h; simp [h] at nz)
    cases h : P.part (src G e) <;> simp [load,h] at z <;> linarith
  obtain ⟨v,cv⟩ := bond_boundary_value s f hi lo ct cf flat
  obtain ⟨e,d⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! h
    obtain ⟨g,hg⟩ := hi
    obtain ⟨t,ht⟩ := lo
    simpa [hg,ht] using dual_connected G s h g t
  let k := corrected P r f (src G e)
  have kv : (k : ℚ) = v := (a.layers.cast_corrected P r _).trans (cv e d).1
  refine ⟨s,k,hi,lo,ct,cf,safe,?_,zero⟩
  intro i di
  have h := cv i di
  rw [←kv,←a.layers.cast_corrected P r (src G i),←a.layers.cast_corrected P r (dst G i)] at h
  exact_mod_cast h

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.Anchored.failure_level
#print axioms HeZhang.FacialMap.Sphere.Branch600.LayerRepair.low_incident_root
