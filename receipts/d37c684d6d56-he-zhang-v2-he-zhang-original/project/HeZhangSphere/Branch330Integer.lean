import HeZhangSphere.Branch330Single
import HeZhangSphere.Branch600Pairing

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- Every actual integer saddle has a rising arm to an integer A peak,
including when the other root ray ends at a fractional saddle. -/
theorem integer_port {q : Face G} (saddle : 2 ≤ arity P r q) :
    ∃ b p w, Lands P r q b (.integer p w) := by
  classical
  have cap := saddle_counts P r sq
  have intPos := Finset.card_pos.mpr (show (Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)).Nonempty
    from ⟨q,Finset.mem_filter.mpr ⟨by simp,saddle⟩⟩)
  have peaks := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  simp only [decide_eq_true_eq] at peaks
  have room : (Finset.univ.filter (CenterPeak P r)).card ≤ 1 := peaks.trans (by omega)
  by_contra! none
  have land {b} (wedge : HighWedge P r q b) : ∃ v, Lands P r q b (.fractional v) := by
    obtain ⟨port,h⟩ := Track.lands P r (Track.start saddle wedge)
    cases port with
    | integer p w => exact False.elim (none b p w h)
    | fractional v => exact ⟨v,h⟩
  rcases saddle_wedges P r saddle with ⟨a,b,ab,wa,wb⟩ | ⟨a,b,ab,wa,wb⟩
  · obtain ⟨u,au⟩ := land wa
    obtain ⟨v,bv⟩ := land wb
    have uv : u ≠ v := by rintro rfl; exact ab (au.unique_origin P r bv).2
    have two := Finset.card_le_card (show {u,v} ⊆ Finset.univ.filter (CenterPeak P r) by
      intro z hz
      rcases Finset.mem_insert.mp hz with eq|eq
      · simp [eq,au.peak P r]
      · simp [Finset.mem_singleton.mp eq,bv.peak P r])
    rw [Finset.card_pair uv] at two
    exact (by omega : ¬(2 ≤ 1)) (two.trans room)
  · obtain ⟨x,wx⟩ := saddle_high_wedge P r saddle
    obtain ⟨v,h⟩ := land wx
    have has : ∃ z : Fin n, Critical P r (center z) := by
      by_contra! no
      simp [no] at peaks
      have m := h.peak P r
      have hit : v ∈ Finset.univ.filter (CenterPeak P r) := Finset.mem_filter.mpr ⟨by simp,m⟩
      rw [peaks] at hit; simp at hit
    obtain ⟨z,crit⟩ := has
    exact Site.noConfusion (double_wedge_exhausts P r sq saddle wa wb ab crit)

theorem integer_repair_all {s : Face G} (saddle : 2 ≤ arity P r s) :
    ∃ (p : Face G) (f : Fin n → ℚ), p.val ∈ A ∧ arity P r p = 0 ∧
      height P r (corner s) < height P r (corner p) ∧ Binary P f ∧
      (supp P f).card + 3 = 2*A.length+B.length ∧
      (∀ x, level P r x < height P r (corner s)/6 → f x = initial P r x) ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = s then 1 else 0) := by
  obtain ⟨_,p,_,land⟩ := integer_port P r part ac bc cc qa qb qc ra sq saddle
  have path := land.integer_strand P r
  let c := classColor (G := G) A B
  have prop := classColor_proper part ac bc cc
  have ep := path.endpoint P r c prop
  have ca : c p = 0 := ep.1.trans ((saddle_root_color P r c prop saddle).trans (by simp [c,classColor,ra]))
  have pa : p.val ∈ A := by
    by_contra outside
    by_cases pb : p.val ∈ B <;> simp [c,classColor,outside,pb] at ca
    all_goals revert ca; decide
  have monot {q t} (a : Strand P r q t) (g : Face G) (eq : t = corner g) : q = g ∨ height P r (corner q) < height P r (corner g) := by
    induction a with
    | peak => exact Or.inl (Site.corner.inj eq)
    | blackEnd | whiteEnd => cases eq
    | extend a _ ih =>
      have h := a.rise
      rcases ih eq with e|e
      · subst_vars; right; omega
      · right; omega
  have up := (monot path p rfl).resolve_left (fun eq => by have := ep.2; subst s; omega)
  obtain ⟨f,bin,cost,low,occ⟩ := path.repair P r
  have init : supp P (initial P r) = Finset.univ.filter (selected P r) := by
    ext e; change (e ∈ Finset.univ.filter (fun e => 0 < load P (fun x => (level P r x : ℚ)) e)) ↔ _
    by_cases h : selected P r e <;> simp [height_load,h]
  exact ⟨p,f,pa,ep.2,up,bin,by rw [cost,init]; exact (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2,low,occ⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_repair_all
