import HeZhangSphere.Branch330ThirdSplit
import HeZhangSphere.Branch330Single

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Follow one side of a one-third saddle, recording a strictly upstairs
path also when the first white centroid is itself a maximum. -/
theorem follow_side {u b x} (h : Third P r u b) (tx : Touch u.val b x) :
    (∃ p : Fin n, CenterPeak P r p ∧ Via (fun z => height P r (center b) < height P r z) (center x) (center p)) ∨
    ∃ g p : Face G, x ∈ g.val ∧ b ∉ g.val ∧ height P r (corner g) = height P r (corner u)+6 ∧
      Strand P r g (corner p) := by
  have hh := third_side_high P r h tx
  have hx : height P r (center b) < height P r (center x) := by omega
  rcases third_entrance P r h tx with immediate | ⟨g,xg,off,rise,z,arm⟩
  · exact Or.inl ⟨x,immediate,hx,.refl⟩
  cases z with
  | corner p => exact Or.inr ⟨g,p,xg,off,rise,arm⟩
  | center v =>
    obtain ⟨c,prop⟩ := face_three_color G
    have hi : height P r (center b) < height P r (corner g) := by omega
    have first := Relation.ReflTransGen.single (r := fun a d => Spoke a d ∧
      height P r (center b) < height P r a ∧ height P r (center b) < height P r d)
      (show _ ∧ _ ∧ _ from ⟨Spoke.back xg,hx,hi⟩)
    exact Or.inl ⟨v,arm.endpoint P r c prop,hx,first.trans (strand_above P r arm hi).2⟩

/-- A white fractional anchor touches two distinct old low faces. -/
def WhiteAnchorLowPair (x : Fin n) : Prop :=
  P.part x = true → ∃ a b : Face G, a ≠ b ∧ x ∈ a.val ∧ x ∈ b.val ∧
    height P r (corner a) ≤ 6*level P r x ∧ height P r (corner b) ≤ 6*level P r x

theorem third_tip_fill {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {u g p : Face G} {b x : Fin n} (h : Third P r u b)
    (tx : Touch u.val b x) (xg : x ∈ g.val) (off : b ∉ g.val)
    (rise : height P r (corner g) = height P r (corner u)+6) (arm : Strand P r g (corner p)) :
    ∃ (x : Fin n) (p c : Face G) (f : Fin n → ℚ), Touch u.val b x ∧ WhiteAnchorLowPair P r x ∧ p.val ∈ B ∧ c.val ∈ C ∧ x ∈ c.val ∧
      arity P r p = 0 ∧ Binary P f ∧ (supp P f).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P f e = 1) ∧ FractionalBands P r x f ∧ AnchorFirstInward P r x f ∧
      ∀ g, occupancyQ P f g = arity P r g +
        (if g = r then 1 else 0) + (if g = p then 1 else 0) + (if g = c then 1 else 0) := by
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨_,_,_,_,wedge,_⟩ := third_terminal P r h
  have cr := wedge_color P r col proper wedge
  have diff : col g ≠ col u := fun eq => off ((around_distinct G col proper xg (touch_ends tx).2 eq).symm ▸ h.incident)
  have arU : arity P r u = if u = r then 0 else 1 := by
    by_cases eq : u = r
    · simp [eq,arity,lows,below,root_height]
    rw [if_neg eq]
    have upper := third_arity P r h
    have nz : arity P r u ≠ 0 := fun z => Nat.lt_asymm (h.rise _ tx)
      (zero_arity_centers P r eq z _ (touch_ends tx).2)
    omega
  obtain ⟨j,f,rep⟩ := root_to_third P r h
  obtain ⟨p,c,F,data⟩ := fill_at_tip P r part ac bc cc qa qb qc ra sq rep arm rise (touch_ends tx).2 xg cr diff (h.corner_ne_root P r) (h.ended_ray P r) (fun c proper => wedge_color P r c proper wedge) arU
  refine ⟨_,p,c,F,tx,?_,data⟩
  intro white
  have rad := height_of_radius P r xg
  simp [phase,white] at rad
  have heightU : height P r (corner u) ≤ 6*level P r x := by
    have hm := height_mod P r (Site.center x)
    simp only [phase,white,if_true] at hm
    unfold level; omega
  obtain ⟨a,d,ad,ba,xa,bd,xd⟩ := edge_faces (touch_adj (List.mem_toFinset.mp u.property) tx)
  exact ⟨a,d,ad,xa,xd,(h.flat a ba).trans_le heightU,(h.flat d bd).trans_le heightU⟩

/-- Both rises from a unique first-residue saddle cannot land at fractional
maxima. Obtain the actual integer-ending arm, repair both sides, and
fill the tip triangle at its white centroid. -/
theorem single_third_arm {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {u b} (h : Third P r u b)
    (single : ∀ v : Fin n, Critical P r (center v) → v = b) :
    ∃ (x : Fin n) (g p : Face G), Touch u.val b x ∧ x ∈ g.val ∧ b ∉ g.val ∧
      height P r (corner g) = height P r (corner u)+6 ∧ Strand P r g (corner p) := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨k,rfl⟩ := L.corners u h.incident
  obtain ⟨a,d,ad,ka,kd⟩ := (by decide : ∀ k : Fin 3, ∃ a d, a ≠ d ∧ k ≠ a ∧ k ≠ d) k
  have ta := (L.touches k a).mpr ka
  have td := (L.touches k d).mpr kd
  have land : ∃ l : Fin 3, k ≠ l ∧ ∃ g p : Face G, L.nbr l ∈ g.val ∧ b ∉ g.val ∧
      height P r (corner g) = height P r (corner (L.face k))+6 ∧ Strand P r g (corner p) := by
    rcases follow_side P r h ta with ⟨v,pk,path⟩|arm
    · rcases follow_side P r h td with ⟨y,pk',other⟩|arm
      · have eq := unique_fractional_peak P r part ac bc cc qa qb qc ra sq single pk' pk
        subst y
        exact False.elim (third_split P r h ta td (fun eq => ad (L.nbrs eq)) ⟨path.1,path.2.trans (via_symm other).2⟩)
      · exact ⟨d,kd,arm⟩
    · exact ⟨a,ka,arm⟩
  obtain ⟨l,kl,g,p,xg,off,rise,arm⟩ := land
  exact ⟨_,g,p,(L.touches _ _).mpr kl,xg,off,rise,arm⟩

theorem single_third_fill {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {u b} (h : Third P r u b)
    (single : ∀ v : Fin n, Critical P r (center v) → v = b) :
    ∃ (x : Fin n) (p c : Face G) (f : Fin n → ℚ), Touch u.val b x ∧ WhiteAnchorLowPair P r x ∧ p.val ∈ B ∧ c.val ∈ C ∧ x ∈ c.val ∧
      arity P r p = 0 ∧ Binary P f ∧ (supp P f).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P f e = 1) ∧ FractionalBands P r x f ∧ AnchorFirstInward P r x f ∧
      ∀ g, occupancyQ P f g = arity P r g +
        (if g = r then 1 else 0) + (if g = p then 1 else 0) + (if g = c then 1 else 0) := by
  obtain ⟨x,g,p,tx,xg,off,rise,arm⟩ := single_third_arm P r part ac bc cc qa qb qc ra sq h single
  exact third_tip_fill P r part ac bc cc qa qb qc ra sq h tx xg off rise arm

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.single_third_fill
