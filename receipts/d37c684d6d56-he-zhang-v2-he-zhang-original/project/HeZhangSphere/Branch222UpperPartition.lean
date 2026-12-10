import HeZhangSphere.Branch222Alternating
import HeZhangSphere.Branch222WhiteBridge

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial)
open private upper_via_center from HeZhangSphere.Branch222WhiteBridge
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- All corners incident to a pure vertex of the high shore belong to
the same strict upper component, even when the vertex itself sits at
the two-thirds separating height. -/
theorem strict_vertex_joins_upper_corners {s : Face G → Bool} {k : ℕ}
    (high : ∀ q : Face G, s q = !s r → 6*k+4 < height P r (corner q))
    {v : Fin n} (pure : Strict s (!s r) v) {q t : Face G} (vq : v ∈ q.val) (vt : v ∈ t.val) :
    Via (fun z => 6*k+4 < height P r z) (corner q) (corner t) := by
  have hq := high q (pure q vq)
  have ht := high t (pure t vt)
  by_cases vh : 6*k+4 < height P r (center v)
  · exact upper_via_center P r vq vt hq ht vh
  cases co : P.part v
  · obtain ⟨a,va,ah⟩ := black_has_low_corner P r co
    have bad := high a (pure a va)
    omega
  · by_cases same : q = t
    · subst t; exact ⟨hq,.refl⟩
    obtain ⟨b,tx,ty⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
      (List.mem_toFinset.mp t.property) vq vt
    have vb := touch_adj (List.mem_toFinset.mp q.property) tx
    have black : P.part b = false := by simp [P.cross _ _ vb,co]
    rcases upper_white_bridge_or_two_thirds P r black (G.symmetric _ _ vb) same
      (touch_ends tx).2 (touch_ends ty).2 vq vt hq ht with hh|⟨p,a,peer,vh'⟩
    · exact hh
    obtain ⟨_,l,_,hp,hv⟩ := two_thirds_trace P r peer
    have ha := high a (pure a peer.opposite)
    rw [peer.low,hp] at ha
    omega

/-- Decomposing a missed high shore along strict upper components
preserves the inward cut on each piece and adds their charges. -/
theorem upper_shore_partition {s : Face G → Bool} {k : ℕ} {H : Fin n → ℚ}
    (high : ∀ q : Face G, s q = !s r → 6*k+4 < height P r (corner q))
    (fixed : ∀ x, level P r x ≤ k → H x = initial P r x)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    {D : Site G → Prop} (higher : ∀ z, 6*k+4 < height P r z → D z) (label : Face G → Bool)
    (constant : ∀ {q t : Face G}, Via D (corner q) (corner t) → label q = label t) :
    let piece (a : Bool) (q : Face G) := if s q = !s r ∧ label q = a then !s r else s r
    (∀ a (e : Edge G), piece a (left G e) ≠ piece a (right G e) →
      H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ)) ∧
    charge P s (!s r) = charge P (piece true) (!s r) + charge P (piece false) (!s r) := by
  classical
  have lift {a b : Site G} (path : Via (fun z => 6*k+4 < height P r z) a b) : Via D a b :=
    ⟨higher _ path.1,path.2.mono (fun _ _ e => ⟨e.1,higher _ e.2.1,higher _ e.2.2⟩)⟩
  let piece (a : Bool) (q : Face G) := if s q = !s r ∧ label q = a then !s r else s r
  have selected {a : Bool} {q : Face G} : piece a q = !s r ↔ s q = !s r ∧ label q = a := by
    by_cases yes : s q = !s r ∧ label q = a
    · simp [piece,yes]
    · rw [show piece a q = s r by exact if_neg yes,iff_false_intro yes]
      cases root : s r <;> simp [root]
  constructor
  · intro a e diff
    by_cases old : s (left G e) ≠ s (right G e)
    · exact cut e old
    have equal : s (left G e) = s (right G e) := Classical.not_not.mp old
    have ll : s (left G e) = !s r := by
      by_contra no
      have rr : s (right G e) ≠ !s r := fun eq => no (equal.trans eq)
      exact diff (by simp [piece,no,rr])
    have rr : s (right G e) = !s r := equal ▸ ll
    have endpoints {x : Fin n} (inc : atVertex x e) : H x = (k : ℚ) := by
      have xl := endpoints_on_face inc (show left G e ∈ sides e by simp [sides])
      have xr := endpoints_on_face inc (show right G e ∈ sides e by simp [sides])
      have xh : ¬6*k+4 < height P r (center x) := by
        intro h
        have tags := constant (lift (upper_via_center P r xl xr (high _ ll) (high _ rr) h))
        exact diff (by simp [piece,ll,rr,tags])
      have rad := height_of_radius P r xl
      have co := height_mod P r (corner (left G e))
      have hi := high _ ll
      simp only [phase] at co
      have kl : level P r x = k := by
        unfold level
        cases px : P.part x <;> simp [phase,px] at rad <;> omega
      rw [fixed x kl.le,initial,kl]
    exact ⟨endpoints (.inl rfl),endpoints (.inr rfl)⟩
  · have old {a : Bool} {x : Fin n} (yes : Strict (piece a) (!s r) x) : Strict s (!s r) x :=
      fun q xq => ((selected).mp (yes q xq)).1
    have casesStrict {x : Fin n} (yes : Strict s (!s r) x) :
        (Strict (piece true) (!s r) x ∧ ¬Strict (piece false) (!s r) x) ∨
          (Strict (piece false) (!s r) x ∧ ¬Strict (piece true) (!s r) x) := by
      obtain ⟨L⟩ := Branch600.link_exists (G := G) x
      let c := L.face 0
      have xc : x ∈ c.val := L.incident 0
      have eq (q : Face G) (xq : x ∈ q.val) : label q = label c :=
        constant (lift (strict_vertex_joins_upper_corners P r high yes xq xc))
      have take : Strict (piece (label c)) (!s r) x := fun q xq => selected.mpr ⟨yes _ xq,eq _ xq⟩
      have other : ¬Strict (piece (!label c)) (!s r) x := by
        intro bad
        have t := (selected.mp (bad c xc)).2
        cases lc : label c <;> simp [lc] at t
      cases lc : label c
      · exact .inr ⟨by simpa [lc] using take,by simpa [lc] using other⟩
      · exact .inl ⟨by simpa [lc] using take,by simpa [lc] using other⟩
    unfold charge
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    let value : ℤ := if P.part x then 1 else -1
    change (if Strict s (!s r) x then value else 0) =
      (if Strict (piece true) (!s r) x then value else 0) +
      (if Strict (piece false) (!s r) x then value else 0)
    by_cases yes : Strict s (!s r) x
    · rcases casesStrict yes with ⟨a,b⟩|⟨a,b⟩ <;> simp [yes,a,b]
    · simp [yes,show ¬Strict (piece true) (!s r) x from fun h => yes (old h),
        show ¬Strict (piece false) (!s r) x from fun h => yes (old h)]

#print axioms strict_vertex_joins_upper_corners
#print axioms upper_shore_partition
end HeZhang.FacialMap.Sphere.Branch222
