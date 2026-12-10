import HeZhangSphere.Branch222Vacancies
import HeZhangSphere.Branch222PairBands

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem level_gap (e : Edge G) :
    level P r (dst G e) ≤ level P r (src G e) + 1 ∧ level P r (src G e) ≤ level P r (dst G e) + 1 := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases c : P.part (src G e)
  · have := level_step r adj c; omega
  · have h : P.part (dst G e) = false := by simp [P.cross _ _ adj,c]
    have := level_step r (G.symmetric _ _ adj) h; omega

/-- Transport the two peak vacancies inward and the source vacancy outward
across an adjacent pair of integer bands. -/
theorem three_transfers_with_bands (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j p t : Face G} {k f} (rep : Branch411.Repaired P r k u f)
    (hi : height P r (corner i) = height P r (corner u)+6)
    (hj : height P r (corner j) = height P r (corner u)+6)
    (a : Strand P r i (corner p)) (b : Strand P r j (corner t)) (colors : c i ≠ c j) :
    ∃ F : Fin n → ℚ, Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      (∀ x, level P r x = height P r (corner u)/6 → F x = initial P r x) ∧
      (∀ x, level P r x < height P r (corner i)/6 → F x = f x) ∧
      (∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = t then 1 else 0) -
        (if g = u then 1 else 0) - (if g = i then 1 else 0) - (if g = j then 1 else 0)) ∧
      ∃ h : Fin n → ℚ, PairBands P r i j h ∧ Binary P h ∧
        (∀ x, level P r x ≤ height P r (corner u)/6 → h x = initial P r x) ∧
        (∀ x, height P r (corner u)/6 ≤ level P r x → F x = h x) := by
  obtain ⟨h,bh,ch,low,occ,bands⟩ := pair_strands_with_bands P r c proper a b colors
  obtain ⟨cf,above,bf⟩ := rep.invariants P r
  let q := initial P r
  have bq : Binary P q := by intro e; unfold q initial; rw [height_load]; split <;> simp
  have bhigh {x} (hx : level P r x < height P r (corner i)/6) : h x = q x := low x (by omega)
  let F := combine q f h
  have bin : Binary P F := by
    intro e
    change load P (combine q f h) e = 0 ∨ load P (combine q f h) e = 1
    rw [combine_load]
    have gap := level_gap P r e
    by_cases cut : height P r (corner u)/6 ≤ level P r (src G e) ∧ height P r (corner u)/6 ≤ level P r (dst G e)
    · have z : load P f e = load P q e := by simp only [load,above _ cut.1,above _ cut.2]; rfl
      rcases bh e with v|v <;> simp [z,v]
    · have s := bhigh (x := src G e) (by omega)
      have v := bhigh (x := dst G e) (by omega)
      have z : load P h e = load P q e := by simp [load,s,v]
      rcases bf e with v|v <;> simp [z,v]
  refine ⟨F,bin,combine_card P bq bf bh bin cf ch,?_,?_,?_,h,bands,bh,?_,?_⟩
  · intro x hx
    simp only [F,combine,bhigh (x := x) (by omega),above _ hx.ge,q,add_sub_cancel_right]; rfl
  · intro x hx
    simp [F,combine,bhigh hx]
  · intro g
    rw [show occupancyQ P F g = _ from combine_occupancy P q f h g,
      repaired_occupancy P r rep,occ,show occupancyQ P q g = _ from initial_occ P r g]
    ring
  · intro x hx
    exact bhigh (by omega)
  · intro x hx
    simp [F,combine,q,above x hx]
    change initial P r x + h x - initial P r x = h x
    ring

theorem three_transfers (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j p t : Face G} {k f} (rep : Branch411.Repaired P r k u f)
    (hi : height P r (corner i) = height P r (corner u)+6)
    (hj : height P r (corner j) = height P r (corner u)+6)
    (a : Strand P r i (corner p)) (b : Strand P r j (corner t)) (colors : c i ≠ c j) :
    ∃ F : Fin n → ℚ, Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      (∀ x, level P r x = height P r (corner u)/6 → F x = initial P r x) ∧
      (∀ x, level P r x < height P r (corner i)/6 → F x = f x) ∧
      ∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = t then 1 else 0) -
        (if g = u then 1 else 0) - (if g = i then 1 else 0) - (if g = j then 1 else 0) := by
  obtain ⟨F,bin,cost,atBand,small,occ,_⟩ := three_transfers_with_bands P r c proper rep hi hj a b colors
  exact ⟨F,bin,cost,atBand,small,occ⟩

#print axioms three_transfers
#print axioms three_transfers_with_bands
end HeZhang.FacialMap.Sphere.Branch222
