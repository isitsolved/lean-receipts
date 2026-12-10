import HeZhangSphere.Branch222IntegerTerminal
import HeZhangSphere.Branch411DoubleCutRollback

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem three_fan_whites_impossible (sq : r.val.length = 4) {h}
    {w₀ w₁ w₂ : Fin n} (n01 : w₀ ≠ w₁) (n02 : w₀ ≠ w₂) (n12 : w₁ ≠ w₂)
    (fans : ∀ w ∈ [w₀,w₁,w₂], ∃ p b, Fan P r p b ∧ height P r (corner p) = 6*h ∧
      w ∈ G.neighbors b ∧ w ∉ p.val) : False := by
  obtain ⟨p₀,b₀,f₀,h₀,a₀,o₀⟩ := fans w₀ (by simp)
  obtain ⟨p₁,b₁,f₁,h₁,a₁,o₁⟩ := fans w₁ (by simp)
  obtain ⟨p₂,b₂,f₂,h₂,a₂,o₂⟩ := fans w₂ (by simp)
  obtain ⟨x,y,rays⟩ := square_root_two_fans P r sq h
  have uniq {a p v q u w w'}
      (A : Arm P r a h p v) (B : Arm P r a h q u)
      (av : w ∈ G.neighbors v) (aw : w ∉ p.val)
      (bv : w' ∈ G.neighbors u) (bw : w' ∉ q.val) : w = w' := by
    obtain ⟨rfl,rfl⟩ := A.deterministic P r B
    exact next_white_unique (A.fan P r).2.1 av bv aw bw
  rcases rays p₀ b₀ f₀ h₀ with E₀|E₀ <;>
    rcases rays p₁ b₁ f₁ h₁ with E₁|E₁ <;>
    rcases rays p₂ b₂ f₂ h₂ with E₂|E₂ <;>
    first | exact n01 (uniq E₀ E₁ a₀ o₀ a₁ o₁) | exact n02 (uniq E₀ E₂ a₀ o₀ a₂ o₂) |
      exact n12 (uniq E₁ E₂ a₁ o₁ a₂ o₂)

/-- At an exceptional white centroid an exterior black is high in
the old shore or is the incoming site of a two-thirds saddle. -/
theorem exceptional_external_high_or_fractional
    {s : Face G → Bool} {h : ℕ} {q : Face G}
    (cut : BoundaryAt (fun g => if g = q then s r else s g) (level P r) h)
    (qh : height P r (corner q) = 6*h) {w b : Fin n}
    (wq : w ∈ q.val) (white : P.part w = true) (wh : level P r w = h)
    (inside : Strict s (!s r) w) (adj : b ∈ G.neighbors w) (out : b ∉ q.val) :
    highShore P r (fun g => if g = q then s r else s g) h b = true ∨
      ∃ p, Branch330.TwoThirds P r p b w q := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have root : S r = s r := by simp [S]
  change BoundaryAt S (level P r) h at cut
  change highShore P r S h b = true ∨ _
  obtain ⟨g,_,_,wg,bg,_,_⟩ := edge_faces adj
  have gn : g ≠ q := fun e => out (e ▸ bg)
  have side : S g = !S r := by simpa [S,gn,root] using inside g wg
  have black : P.part b = false := by simp [P.cross _ _ adj,white]
  have bw := G.symmetric _ _ adj
  have ge : h ≤ level P r b := by rcases level_step r bw black with a|a <;> omega
  rcases eq_or_lt_of_le ge with eq|up
  · obtain ⟨p,bp,ph⟩ := black_has_low_corner P r black
    have pm := height_mod P r (corner p)
    simp only [phase] at pm
    have pk : height P r (corner p) = 6*h := by unfold level at eq; omega
    have wp : w ∉ p.val := by
      intro wp
      have pn : p ≠ q := fun e => out (e ▸ bp)
      have rootP := low_corner_root P r cut pk.le
      have ps : S p = !S r := by simpa [S,pn,root] using inside p wp
      have bad := rootP.symm.trans ps
      cases c : S r <;> simp [c] at bad
    have fan : Fan P r p b := by
      refine ⟨black,bp,?_⟩
      intro a ba ap
      have wa := other_corners_shared bw bp wp ba ap
      have an : a ≠ q := fun e => out (e ▸ ba)
      have Sside : S a = !S r := by simpa [S,an,root] using inside a wa
      have low : ¬height P r (corner a) ≤ 6*h := by
        intro hh
        have bad := (low_corner_root P r cut hh).symm.trans Sside
        cases c : S r <;> simp [c] at bad
      have rad := height_of_radius P r wa
      have hm := height_mod P r (corner a)
      simp [phase,white] at hm rad
      unfold level at wh
      omega
    exact Or.inr ⟨p,⟨fan,bw,wp,wq,out,qh.trans pk.symm⟩⟩
  · exact Or.inl (decide_eq_true ⟨up,side ▸ strict_off_level cut up.ne' bg⟩)

/-- If the restored band uses both source rays for its low white ears,
each pure white centroid of the exceptional face has its external
black neighbor strictly high. An equal external neighbor would support
a third distinct fan white in the same band. -/
theorem exceptional_white_external_high (sq : r.val.length = 4)
    {s : Face G → Bool} {h : ℕ} {q : Face G}
    (_qr : q ≠ r)
    (cut : BoundaryAt (fun g => if g = q then s r else s g) (level P r) h)
    (two : 2 ≤ (lowWhites P r (fun g => if g = q then s r else s g) h).card) {w b : Fin n}
    (wq : w ∈ q.val) (white : P.part w = true) (wh : level P r w = h)
    (inside : Strict s (!s r) w) (adj : b ∈ G.neighbors w) (out : b ∉ q.val) :
    highShore P r (fun g => if g = q then s r else s g) h b = true := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have root : S r = s r := by simp [S]
  change BoundaryAt S (level P r) h at cut
  change 2 ≤ (lowWhites P r S h).card at two
  change highShore P r S h b = true
  obtain ⟨g,_,_,wg,bg,_,_⟩ := edge_faces adj
  have gn : g ≠ q := fun e => out (e ▸ bg)
  have side : S g = !S r := by simpa [S,gn,root] using inside g wg
  have black : P.part b = false := by simp [P.cross _ _ adj,white]
  have bw := G.symmetric _ _ adj
  have ge : h ≤ level P r b := by rcases level_step r bw black with a|a <;> omega
  rcases eq_or_lt_of_le ge with eq|up
  · obtain ⟨p,bp,ph⟩ := black_has_low_corner P r black
    have pm := height_mod P r (corner p)
    simp only [phase] at pm
    have pk : height P r (corner p) = 6*h := by unfold level at eq; omega
    have wp : w ∉ p.val := by
      intro wp
      have pn : p ≠ q := fun e => out (e ▸ bp)
      have rootP := low_corner_root P r cut pk.le
      have ps : S p = !S r := by simpa [S,pn,root] using inside p wp
      have bad := rootP.symm.trans ps
      cases c : S r <;> simp [c] at bad
    have fan : Fan P r p b := by
      refine ⟨black,bp,?_⟩
      intro a ba ap
      have wa := other_corners_shared bw bp wp ba ap
      have an : a ≠ q := fun e => out (e ▸ ba)
      have Sside : S a = !S r := by simpa [S,an,root] using inside a wa
      have low : ¬height P r (corner a) ≤ 6*h := by
        intro hh
        have bad := (low_corner_root P r cut hh).symm.trans Sside
        cases c : S r <;> simp [c] at bad
      have rad := height_of_radius P r wa
      have hm := height_mod P r (corner a)
      simp [phase,white] at hm rad
      unfold level at wh
      omega
    obtain ⟨i,mi,k,mk,ik⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r S h).card by omega)
    have ear {x} (m : x ∈ lowWhites P r S h) :
        x ≠ w ∧ ∃ p b, Fan P r p b ∧ height P r (corner p) = 6*h ∧
          x ∈ G.neighbors b ∧ x ∉ p.val := by
      obtain ⟨c,atH,pure⟩ := (Finset.mem_filter.mp m).2
      refine ⟨?_,strict_white_has_fan P r cut c atH pure⟩
      rintro rfl
      have bad : s r = !s r := by simpa [S,root] using pure q wq
      cases h : s r <;> simp [h] at bad
    obtain ⟨iw,fi⟩ := ear mi
    obtain ⟨kw,fk⟩ := ear mk
    refine False.elim (three_fan_whites_impossible P r sq (h := h) ik iw kw ?_)
    intro x hx
    have hx' : x = i ∨ x = k ∨ x = w := by simpa using hx
    rcases hx' with rfl|rfl|rfl
    · exact fi
    · exact fk
    · exact ⟨p,b,fan,pk,bw,wp⟩
  · exact decide_eq_true ⟨up,side ▸ strict_off_level cut up.ne' bg⟩

/-- Every pure white of the exceptional face sits on the restored
threshold. The one white below that threshold is the mixed centroid
of the incoming rhombus. -/
theorem exceptional_white_level {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    {w : Fin n} (wq : w ∈ q.val) (white : P.part w = true) (pure : Strict s (!s r) w) :
    level P r w = j+1 := by
  obtain ⟨p,u,z,fan,arr,_,changed,rootU,rootZ⟩ := rep.exception_band P r cut qh.le opp
  have rad := height_of_radius P r wq
  simp [phase,white,qh] at rad
  have le : level P r w ≤ j+1 := by unfold level; omega
  have wu : w ≠ u := fun e => by simp [e,fan.1] at white
  have wz : w ≠ z := by
    rintro rfl
    obtain ⟨g,_,_,ug,zg,_,_⟩ := edge_faces arr.across
    have bad := (rootU g ug).symm.trans (pure g zg)
    cases c : s r <;> simp [c] at bad
  have notLow : ¬ f w < (j : ℚ)+1 := by
    intro low
    have bad := (rep.low_shore P r j s cut w low q wq).symm.trans opp
    cases c : s r <;> simp [c] at bad
  refine le_antisymm le (le_of_not_gt (fun lo => notLow ?_))
  by_cases atJ : level P r w = j
  · have fixed : f w = Branch411.initial P r w := by simpa [wu,wz] using changed w atJ
    rw [fixed,Branch411.initial,atJ]
    linarith
  · have hn : (level P r w : ℚ)+1 ≤ j := by exact_mod_cast (show level P r w + 1 ≤ j by omega)
    rcases rep.range P r w with eq|eq <;> unfold Branch411.initial at eq <;> linarith

#print axioms exceptional_external_high_or_fractional
#print axioms exceptional_white_level
#print axioms exceptional_white_external_high

end HeZhang.FacialMap.Sphere.Branch222
