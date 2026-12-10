import HeZhangSphere.LowEars

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

noncomputable def plateauWhites (P : Bipartition G) (p : Fin n → Nat) (s : Face G → Bool)
    (b : Bool) (k : Nat) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun w => P.part w = true ∧ p w = k ∧ Strict s b w)

noncomputable def lowWhites (P : Bipartition G) (r : Face G) (s : Face G → Bool) (k : Nat) :=
  plateauWhites P (level P r) s (!s r) k

theorem lowWhites_card (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (level P r) k) : (lowWhites P r s k).card ≤ 2 := by
  classical
  let W (base w : Fin n) := ∃ p b, Fold.Arm P r base k p b ∧ w ∈ G.neighbors b ∧ w ∉ p.val
  have unique {base w z} (a : W base w) (b : W base z) : w = z := by
    obtain ⟨p,b,arm,bw,wp⟩ := a
    obtain ⟨t,c,arm',cz,zt⟩ := ‹W base z›
    obtain ⟨rfl,rfl⟩ := arm.deterministic P r arm'
    exact Fold.next_white_unique (arm.fan P r).2.1 bw cz wp zt
  let witness (base : Fin n) := if h : ∃ w, W base w then h.choose else base
  have eq {base w} (a : W base w) : w = witness base := by
    have ex : ∃ w, W base w := ⟨w,a⟩
    rw [show witness base = ex.choose by simp [witness,ex]]
    exact unique a ex.choose_spec
  obtain ⟨u,v,arms⟩ := Fold.square_root_two_fans P r sq k
  have sub : lowWhites P r s k ⊆ {witness u,witness v} := by
    intro w hw
    obtain ⟨white,l,pure⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨p,b,fan,pk,bw,wp⟩ := strict_white_has_fan P r cut white l pure
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases arms p b fan pk with a|a
    · exact Or.inl (eq ⟨p,b,a,bw,wp⟩)
    · exact Or.inr (eq ⟨p,b,a,bw,wp⟩)
  exact (Finset.card_le_card sub).trans (by by_cases e : witness u = witness v <;> simp [e])

noncomputable def highPart (p : Fin n → Nat) (s : Face G → Bool) (b : Bool) (k : Nat)
    (x : Fin n) : Bool := by classical exact decide (k < p x ∧ Strict s b x)

noncomputable def highShore (P : Bipartition G) (r : Face G) (s : Face G → Bool) (k : Nat) :=
  highPart (level P r) s (!s r) k

private theorem vertex_face (x : Fin n) : ∃ f : Face G, x ∈ f.val := by
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by rw [G.cubic]; decide : 0 < (G.neighbors x).length)
  obtain ⟨f,hf,d⟩ := dart_iff.mp hy
  exact ⟨⟨f,List.mem_toFinset.mpr hf⟩,(dart_ends d).1⟩

/-- The opposite shore contains whole high components. Its only possible
negative terms outside them are the white low ears traced to the source. -/
theorem plateau_charge_bound (P : Bipartition G) (p : Fin n → Nat) {s b k}
    (mono : ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x)
    (cut : BoundaryAt s p k) (ge_of_pure : ∀ x, Strict s b x → k ≤ p x) :
    (boundaryLength (G := G) (highPart p s b k) : ℤ) ≤
      -3 * charge P s b + 3 * (plateauWhites P p s b k).card := by
  classical
  let R := highPart p s b k
  have hi (x) (h : R x = true) : k+1 ≤ p x := (of_decide_eq_true h).1
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (high : k+1 ≤ p y) : R y = true := by
    obtain ⟨f,hf,d⟩ := dart_iff.mp adj
    let g : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
    obtain ⟨xg,yg⟩ := dart_ends d
    have sx := (of_decide_eq_true hx).2 g xg
    exact decide_eq_true ⟨high,fun t yt => (strict_off_level cut (by omega : p y ≠ k) (f := g) yg t yt).trans sx⟩
  have h := corrected_charge_of_order P p mono (k+1) R s b hi closed
  have point (x : Fin n) :
      -(if x ∈ plateauWhites P p s b k then (1 : ℤ) else 0) ≤
      ((if Strict s b x ∧ !R x then spin P x else 0) - (if R x ∧ ¬Strict s b x then spin P x else 0)) := by
    by_cases hs : Strict s b x
    · have ge := ge_of_pure x hs
      rcases eq_or_lt_of_le ge with eq|lt
      · cases c : P.part x <;> simp [R,highPart,plateauWhites,spin,hs,← eq,c]
      · cases c : P.part x <;> simp [R,highPart,plateauWhites,spin,hs,lt,Ne.symm lt.ne,c]
    · simp [R,highPart,plateauWhites,hs]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  change _ ≤ correction P s b R at bound
  rw [Finset.sum_neg_distrib,← Finset.sum_filter] at bound
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one] at bound
  change (boundaryLength (G := G) R : ℤ) ≤ _
  linarith

theorem opposite_charge_bound (P : Bipartition G) (r : Face G) {s k}
    (cut : BoundaryAt s (level P r) k) :
    (boundaryLength (G := G) (highShore P r s k) : ℤ) ≤
      -3 * charge P s (!s r) + 3 * (lowWhites P r s k).card := by
  apply plateau_charge_bound P (level P r) _ cut
  · intro x hs
    by_contra! low
    obtain ⟨f,hf⟩ := vertex_face (G := G) x
    have e := (low_strict_root P r cut low f hf).symm.trans (hs f hf)
    cases b : s r <;> simp [b] at e
  · intro x y adj black
    rcases level_step r adj black with eq|eq <;> omega

/-- At a square point root, a balanced missed bond has total high boundary
at most six, uniformly in all square quotas. -/
theorem balanced_short_boundary (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (level P r) k) (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s k) ≤ 6 := by
  have a := opposite_charge_bound P r cut
  rw [zero] at a
  have b := lowWhites_card P r sq cut
  omega

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.balanced_short_boundary
