import HeZhangSphere.Takeover222CompleteUpperCoarea

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private ringWeight link_sides sum_incident_edges weight_from_sides from HeZhangSphere.Split222RelayBelowCoarea
open private shoreRingLabel local_shore_ring_weight from HeZhangSphere.Takeover222CompleteUpperCoarea

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem ring_weight_at_vertex {s : Face G → Bool} {k : ℕ} {x : Fin n}
    (L : Link (G := G) x) :
    let l := shoreRingLabel P r s k
    (∑ e : Edge G, if atVertex x e then ringWeight (l (left G e)) (l (right G e)) else 0) =
      ∑ i : Fin 3, ringWeight (l (L.face (i+1))) (l (L.face (i+2))) := by
  classical
  dsimp only
  rw [sum_incident_edges L]
  apply Finset.sum_congr rfl
  intro i _
  exact weight_from_sides (shoreRingLabel P r s k) (link_sides L i)

open Classical in
private theorem flat_black_gives_two {s : Face G → Bool} {k : ℕ} {x : Fin n}
    (flat : ∀ g, x ∈ g.val → height P r (corner g) = 6*k)
    (touch : ∃ g, x ∈ g.val ∧ s g = !s r) :
    let l := shoreRingLabel P r s k
    (∑ e : Edge G, if atVertex x e then ringWeight (l (left G e)) (l (right G e)) else 0) =
      (if Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k then 2 else 0) - 2 := by
  classical
  dsimp only
  obtain ⟨L⟩ := link_exists (G := G) x
  let f (i : Fin 3) := shoreRingLabel P r s k (L.face i)
  have nonzero (i : Fin 3) : f i = 1 ↔ s (L.face i) = !s r := by
    simp [f,shoreRingLabel,flat _ (L.incident i)]
    cases b : s r <;> cases a : s (L.face i) <;> simp [a,b]
  have vals (i : Fin 3) : f i = 0 ∨ f i = 1 := by
    simp [f,shoreRingLabel,flat _ (L.incident i)]
    exact Classical.em _
  have existsOne : ∃ i, f i = 1 := by
    obtain ⟨g,xg,gn⟩ := touch
    obtain ⟨i,ig⟩ := L.corners g xg
    exact ⟨i,(nonzero i).mpr (ig.symm ▸ gn)⟩
  have iffAll : (∀ i, f i = 1) ↔
      Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k := by
    constructor
    · intro all
      refine ⟨fun g xg => ?_,_,L.incident 0,flat _ (L.incident 0)⟩
      obtain ⟨i,ig⟩ := L.corners g xg
      exact ig ▸ (nonzero i).mp (all i)
    · exact fun h i => (nonzero i).mpr (h.1 _ (L.incident i))
  have table : ∀ f : Fin 3 → Fin 3, (∀ i, f i = 0 ∨ f i = 1) → (∃ i, f i = 1) →
      (∑ i : Fin 3, ringWeight (f (i+1)) (f (i+2))) = (if ∀ i, f i = 1 then 2 else 0) - 2 := by decide
  rw [ring_weight_at_vertex P r L]
  change (∑ i : Fin 3, ringWeight (f (i+1)) (f (i+2))) = _
  rw [table f vals existsOne]
  simp only [iffAll]

open Classical in
/-- A flat black triangle opposite the root compensates for one white
peak without a higher nonroot face on the bounded old ring. -/
theorem upper_relay_bounded_width_one_white_peak {s : Face G → Bool} {k : ℕ}
    (bounded : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    (pureAt : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (ears : fullEars P r (k+1) = ∅)
    (M : Perfect G) (paired : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x))
    {v w : Fin n} (black : P.part v = false) (white : P.part w = true) (vLayer : level P r v = k)
    (flat : ∀ g, v ∈ g.val → height P r (corner g) = 6*k)
    (touch : ∃ g, v ∈ g.val ∧ s g = !s r)
    (whiteHigh : ∀ x, x ≠ w → P.part x = true → level P r x = k →
      (∃ g : Face G, x ∈ g.val ∧ s g = !s r) →
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) ∧ s g = !s r)
    (crossings : (Finset.univ.filter (fun e : Edge G =>
      s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)).card ≤ 3) :
    boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤ 3 := by
  classical
  apply upper_relay_bounded_width_of_loss P r bounded pureAt ears M paired
  let correction (x : Fin n) : ℤ := (if x = w then 2 else 0) - (if x = v then 2 else 0)
  apply upper_relay_lost_white_excess_of_local P r correction
  · simp [correction,Finset.sum_sub_distrib]
  · exact crossings
  intro x
  let l := shoreRingLabel P r s k
  let weight (e : Edge G) := ringWeight (l (left G e)) (l (right G e))
  let weighted := ∑ e : Edge G, if atVertex x e then weight e else 0
  let lost := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  have different : v ≠ w := by intro eq; simp [eq,white] at black
  by_cases lev : level P r x = k
  · have key := local_shore_ring_weight P r (s := s) lev
    change weighted ≤ (if lost then 2 else 0) ∧ _ at key
    have scale (a : ℤ) :
        (∑ e : Edge G, if atVertex x e then a * weight e else 0) = a * weighted := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : atVertex x e <;> simp [h]
    change (∑ e : Edge G, if atVertex x e then (if level P r x = k then spin P x else 0) * weight e
      else 0) ≤ (if P.part x = false ∧ level P r x = k ∧ lost then 2 else 0) -
        (if P.part x = true ∧ level P r x = k ∧ lost then 2 else 0) + correction x
    simp only [lev,if_true,true_and,and_true,scale]
    cases color : P.part x
    · have xw : x ≠ w := by intro eq; simp [eq,white] at color
      by_cases xv : x = v
      · subst x
        have slack := flat_black_gives_two P r (s := s) flat touch
        change weighted = (if lost then 2 else 0) - 2 at slack
        simp [correction,black,spin,different]
        omega
      · simpa [correction,color,spin,xw,xv] using key.1
    · have xv : x ≠ v := by intro eq; simp [eq,black] at color
      by_cases xw : x = w
      · subst x
        obtain ⟨L⟩ := link_exists (G := G) w
        let f (i : Fin 3) := l (L.face i)
        have ring : weighted = ∑ i : Fin 3, ringWeight (f (i+1)) (f (i+2)) :=
          ring_weight_at_vertex P r L
        have lower : ∀ f : Fin 3 → Fin 3, -2 ≤ ∑ i : Fin 3, ringWeight (f (i+1)) (f (i+2)) := by decide
        have nonnegative : ∀ f : Fin 3 → Fin 3, (∀ i, f i ≠ 0) →
            0 ≤ ∑ i : Fin 3, ringWeight (f (i+1)) (f (i+2)) := by decide
        by_cases h : lost
        · have all (i : Fin 3) : f i ≠ 0 := by
            have opp := h.1 _ (L.incident i)
            have ne : !s r ≠ s r := (by decide : ∀ b : Bool, !b ≠ b) _
            simp [f,l,shoreRingLabel,opp,ne]
            split <;> decide
          have lo := nonnegative f all
          simp [correction,white,spin,Ne.symm different,h]
          omega
        · have lo := lower f
          simp [correction,white,spin,Ne.symm different,h]
          omega
      · have nonnegative : (if lost then 2 else 0) ≤ weighted := by
          by_cases someFace : ∃ q : Face G, x ∈ q.val ∧ s q = !s r
          · exact (key.2 (whiteHigh x xw color lev someFace)).ge
          · have vanish : weighted = 0 := by
              apply Finset.sum_eq_zero
              intro e _
              by_cases on : atVertex x e
              · have root {q : Face G} (qs : q ∈ sides e) : s q = s r :=
                  (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _
                    (fun h => someFace ⟨q,endpoints_on_face on qs,h⟩)
                simp [weight,l,shoreRingLabel,ringWeight,on,
                  root (show left G e ∈ sides e by simp [sides]),
                  root (show right G e ∈ sides e by simp [sides])]
              · simp [on]
            have notLost : ¬lost := fun ⟨pure,g,xg,_⟩ => someFace ⟨g,xg,pure g xg⟩
            simp [notLost,vanish]
        simp [correction,color,spin,xv,xw]
        omega
  · have xv : x ≠ v := fun eq => lev (eq.symm ▸ vLayer)
    dsimp only
    simp [lev,correction,xv]
    split <;> decide

#print axioms upper_relay_bounded_width_one_white_peak

end HeZhang.FacialMap.Sphere.Branch222
