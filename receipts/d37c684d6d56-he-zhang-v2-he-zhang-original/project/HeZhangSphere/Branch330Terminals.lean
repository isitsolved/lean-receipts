import HeZhangSphere.Branch330Entrances
import HeZhangSphere.Branch330NoFraction

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- At every actual two-thirds stop the C arm necessarily reaches a fractional
maximum. No assumption about the number, residue, or heights of the other stops. -/
theorem two_thirds_fractional_end {u s : Face G} {b w : Fin n} (h : TwoThirds P r u b w s) :
    ∃ (g : Face G) (v : Fin n), g.val ∈ C ∧ b ∈ g.val ∧ w ∈ g.val ∧
      Strand P r g (center v) ∧ CenterPeak P r v := by
  classical
  let c := classColor (G := G) A B
  have prop := classColor_proper part ac bc cc
  obtain ⟨i,j,ij,bi,wi,bj,wj,si,sj⟩ := two_thirds_strands P r h
  have cr := fan_root_color P r c prop h.fan
  have cu : c u = 0 := cr.trans (by simp [c,classColor,ra])
  have ci : c i ≠ 0 := fun e => h.outside ((around_distinct G c prop bi h.fan.2.1 (e.trans cu.symm)) ▸ wi)
  have cj : c j ≠ 0 := fun e => h.outside ((around_distinct G c prop bj h.fan.2.1 (e.trans cu.symm)) ▸ wj)
  have sep : c i ≠ c j := fun e => ij (around_distinct G c prop bi bj e)
  have one : c i = 2 ∨ c j = 2 := by
    have finite : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → a = 2 ∨ b = 2 := by decide
    exact finite _ _ ci cj sep
  have member {g : Face G} (eq : c g = 2) : g.val ∈ C := by
    have a : g.val ∉ A := by intro z; simp [c,classColor,z] at eq; revert eq; decide
    have b : g.val ∉ B := by intro z; simp [c,classColor,a,z] at eq; revert eq; decide
    simpa [a,b] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  have no := (exact_profile P r part ac bc cc qa qb qc ra sq).1
  have land {g : Face G} (cg : c g = 2) (path : ∃ z, Strand P r g z) :
      ∃ v, Strand P r g (center v) ∧ CenterPeak P r v := by
    obtain ⟨z,path⟩ := path
    have endpt := path.endpoint P r c prop
    cases z with
    | center v => exact ⟨_,path,endpt⟩
    | corner p =>
      have cp := member (endpt.1.trans cg)
      have zp : valence P r p.val = 0 := by simpa [valence,List.mem_toFinset.mp p.property] using endpt.2
      exact False.elim (List.count_eq_zero.mp no (List.mem_map.mpr ⟨_,cp,zp⟩))
  rcases one with a|a
  · obtain ⟨v,path,peak⟩ := land a si
    exact ⟨i,v,member a,bi,wi,path,peak⟩
  · obtain ⟨v,path,peak⟩ := land a sj
    exact ⟨j,v,member a,bj,wj,path,peak⟩

/-- Without an integer saddle the actual support has precisely two holes,
the source and the unique B peak, even in the presence of fractional stops. -/
theorem two_holes_of_no_integer (none : ∀ g : Face G, arity P r g < 2) :
    ∃ p : Face G, p.val ∈ B ∧ p ≠ r ∧
      ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1 := by
  classical
  have prof := exact_profile P r part ac bc cc qa qb qc ra sq
  have has : 0 ∈ B.map (valence P r) := List.count_pos_iff.mp (by rw [prof.2.1]; decide)
  obtain ⟨v,vb,zv⟩ := List.mem_map.mp has
  have mem : v ∈ G.faces := part.mem_iff.mp (by simp [vb])
  let p : Face G := ⟨v,List.mem_toFinset.mpr mem⟩
  have p0 : arity P r p = 0 := by simpa [valence,p,mem] using zv
  have pr : p ≠ r := by
    intro eq
    have apart := (List.pairwise_append.mp (List.pairwise_append.mp
      (part.nodup_iff.mpr (faces_nodup G))).1).2.2
    exact apart _ ra _ vb (congrArg Subtype.val eq).symm
  have root : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have bound := Branch222.support_balance P r sq
  have empty : (Finset.univ.filter (fun q : Face G => arity P r q = 2)) = ∅ := by
    ext q; have := none q; simp; omega
  rw [empty,Finset.card_empty,Nat.add_zero] at bound
  have ia := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have ic := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  let S := Finset.univ.filter (fun q : Face G => q ≠ r ∧ arity P r q = 0)
  have card : S.card = 1 := by
    have cost := prof.2.2.2
    change (Finset.univ.filter (fun q : Face G => q ≠ r ∧ arity P r q = 0)).card = 1; omega
  have eq := Finset.eq_of_subset_of_card_le (show {p} ⊆ S by simp [S,pr,p0]) (by simp [card])
  refine ⟨p,vb,pr,fun g => ?_⟩
  by_cases gr : g = r
  · subst g; simp [root]
  by_cases gp : g = p
  · subst g; simp [p0]
  have absent : g ∉ S := by rw [←eq]; simpa using gp
  have pos : arity P r g ≠ 0 := fun h => absent (Finset.mem_filter.mpr ⟨by simp,gr,h⟩)
  simp [gr,gp]; have := none g; omega

/-- When the square source has no critical site at all, every high wedge at
a non-root corner ascends to one and the same B peak. -/
theorem saddle_free_destination (free : ∀ z : Site G, ¬Critical P r z) :
    ∃ p : Face G, p.val ∈ B ∧ p ≠ r ∧ ∀ (q : Face G) (b : Fin n),
      q ≠ r → HighWedge P r q b → Strand P r q (corner p) := by
  classical
  obtain ⟨p,pb,pr,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq
    (fun g => Nat.lt_of_not_ge (free (corner g)))
  have none := fun x => free (center x)
  have bound := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  simp [none] at bound
  have noPeak (x : Fin n) : ¬CenterPeak P r x := by
    intro h
    have : x ∈ Finset.univ.filter (fun x : Fin n => decide (CenterPeak P r x)) := by simp [h]
    simp_all
  refine ⟨p,pb,pr,?_⟩
  intro q b qr wedge
  obtain ⟨dest,path⟩ := wedge_strand P r wedge
  have toPeak {g t} (walk : Strand P r g t) (gr : g ≠ r) : t = corner p := by
    induction walk with
    | @peak g z =>
      rw [slots] at z
      by_cases gp : g = p
      · simp [gp]
      · simp [gr,gp] at z
    | blackEnd _ z | whiteEnd _ _ z => exact False.elim (noPeak _ z)
    | extend a _ ih =>
      apply ih
      intro eq
      have rise := a.rise
      rw [eq,root_height] at rise
      omega
  exact toPeak path qr ▸ path

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_fractional_end
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_holes_of_no_integer
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_destination
