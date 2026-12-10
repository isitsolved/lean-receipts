import HeZhangSphere.Branch330MainPathLayer
import HeZhangSphere.Branch222Common

namespace HeZhang.FacialMap.Sphere.Branch330
open Branch600
variable {n : ℕ} {G : Map n}

theorem main_sides (P : Bipartition G) (e : Edge G) :
    sides e = {tail P e,head P e} := by
  cases c : P.part (src G e)
  · simp [tail,head,sides,c]
  · simp [tail,head,sides,c,Finset.pair_comm]

private theorem no_shared_orientation (P : Bipartition G) (x : Fin n)
    {e d : Edge G} (xe : atVertex x e) (xd : atVertex x d) (ne : e ≠ d) :
    tail P e ≠ tail P d ∧ head P e ≠ head P d := by
  classical
  let f := anchorPotential P (fun _ => 0) x
  have wt (e : Edge G) : load P f e = if atVertex x e then 1 else 0 := by
    rw [show f = _ from rfl,anchor_load]
    simp [load]
  have bin : Binary P f := by intro e; rw [wt]; split <;> simp
  have pos (e : Edge G) (h : atVertex x e) : e ∈ supp P f := by simp [supp,wt,h]
  have two (p : Edge G → Face G) (g : Face G) (eg : p e = g) (dg : p d = g)
      (one : ((Finset.univ.filter (fun z => z ∈ supp P f ∧ p z = g)).card : ℚ) = 1) :
      False := by
    let S := Finset.univ.filter (fun z => z ∈ supp P f ∧ p z = g)
    have se : e ∈ S := Finset.mem_filter.mpr ⟨by simp,pos e xe,eg⟩
    have sd : d ∈ S := Finset.mem_filter.mpr ⟨by simp,pos d xd,dg⟩
    have atLeast := Finset.one_lt_card.mpr ⟨e,se,d,sd,ne⟩
    have size : S.card = 1 := by exact_mod_cast one
    omega
  have once {g : Face G} (side : g ∈ sides e) : occupancyQ P f g = 1 := by
    have xg : x ∈ g.val := by
      obtain ⟨s,t⟩ := side_contains side
      rcases xe with rfl|rfl <;> assumption
    rw [show f = _ from rfl,Branch222.anchor_occupancy]
    have z : signedValue P (fun _ => 0) = fun _ => 0 := by
      funext v
      cases hv : P.part v <;> simp [signedValue,hv]
    simp [occupancyQ,z,List.map_const',xg]
  constructor
  · intro eq
    have h := (degree_eq_occupancy P f bin (tail P e)).1
    rw [once (by rw [main_sides P e]; simp)] at h
    exact two (tail P) (tail P e) rfl eq.symm h
  · intro eq
    have h := (degree_eq_occupancy P f bin (head P e)).2
    rw [once (by rw [main_sides P e]; simp)] at h
    exact two (head P) (head P e) rfl eq.symm h

private theorem color_step_at (P : Bipartition G)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e)) (x : Fin n)
    {e d : Edge G} (xe : atVertex x e) (xd : atVertex x d) :
    c (head P e) - c (tail P e) = c (head P d) - c (tail P d) := by
  classical
  by_cases ed : e = d
  · rw [ed]
  obtain ⟨L⟩ := link_exists (G := G) x
  have around {e : Edge G} (xe : atVertex x e) {g : Face G} (ge : g ∈ sides e) : x ∈ g.val := by
    obtain ⟨s,t⟩ := side_contains ge
    rcases xe with rfl|rfl <;> assumption
  have tailAt {e : Edge G} (xe : atVertex x e) : x ∈ (tail P e).val :=
    around xe (by rw [main_sides P e]; simp)
  have headAt {e : Edge G} (xe : atVertex x e) : x ∈ (head P e).val :=
    around xe (by rw [main_sides P e]; simp)
  have ne {e : Edge G} : c (tail P e) ≠ c (head P e) := by
    cases p : P.part (src G e)
    · simpa [tail,head,p] using proper e
    · simpa [tail,head,p] using (proper e).symm
  obtain ⟨i,it⟩ := L.corners _ (tailAt xe)
  obtain ⟨j,jh⟩ := L.corners _ (headAt xe)
  obtain ⟨k,kt⟩ := L.corners _ (tailAt xd)
  obtain ⟨l,lh⟩ := L.corners _ (headAt xd)
  have ij : i ≠ j := fun eq => ne (congrArg c (it.symm.trans (eq ▸ jh)))
  have kl : k ≠ l := fun eq => ne (congrArg c (kt.symm.trans (eq ▸ lh)))
  have different := no_shared_orientation P x xe xd ed
  have ik : i ≠ k := fun eq => different.1 (it.symm.trans (eq ▸ kt))
  have jl : j ≠ l := fun eq => different.2 (jh.symm.trans (eq ▸ lh))
  have meet : i = l ∨ j = k := (by decide : ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
    i ≠ k → j ≠ l → i = l ∨ j = k) i j k l ij kl ik jl
  have opposites : ¬(tail P e = head P d ∧ head P e = tail P d) := by
    rintro ⟨u,v⟩
    apply ed (sides_injective _)
    rw [main_sides P e,main_sides P d,u,v,Finset.pair_comm]
  have step : ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → b-a = c-b := by decide
  rcases meet with il|jk
  · have ht : tail P e = head P d := it.symm.trans (il ▸ lh)
    have tg : tail P d ≠ head P e := fun eq => opposites ⟨ht,eq.symm⟩
    have same := step (c (tail P d)) (c (head P d)) (c (head P e)) ne
      (fun eq => ne ((congrArg c ht).trans eq))
      (fun eq => tg (around_distinct G c proper (tailAt xd) (headAt xe) eq))
    rw [ht]
    exact same.symm
  · have ht : head P e = tail P d := jh.symm.trans (jk ▸ kt)
    have tg : tail P e ≠ head P d := fun eq => opposites ⟨eq,ht⟩
    have same := step (c (tail P e)) (c (head P e)) (c (head P d)) ne
      (fun eq => ne ((congrArg c ht).symm.trans eq))
      (fun eq => tg (around_distinct G c proper (tailAt xe) (headAt xd) eq))
    simpa only [ht] using same

/-- The color increment in the actual dual orientation is constant on
all edges. The three directed edges at a primal vertex have the same
increment in `ZMod 3`, which propagates across the connected primal map. -/
theorem main_color_step (P : Bipartition G)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    (e d : Edge G) : c (head P e) - c (tail P e) = c (head P d) - c (tail P d) := by
  classical
  have inc (x : Fin n) : ∃ e : Edge G, atVertex x e := by
    obtain ⟨y,xy⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors x).length by rw [G.cubic]; decide)
    exact ⟨undirected (dartOf G xy),(dart_incident (dartOf G xy)).1⟩
  choose ref href using inc
  let s (v : Fin n) := c (head P (ref v)) - c (tail P (ref v))
  have get (e : Edge G) {x : Fin n} (hx : atVertex x e) : s x = c (head P e) - c (tail P e) :=
    color_step_at P c proper x (href x) hx
  have eq : s (src G e) = s (src G d) := primal_connected G s
    (fun e => (get e (.inl rfl)).trans ((get e (.inr rfl)).symm)) _ _
  exact (get e (.inl rfl)).symm.trans (eq.trans (get d (.inl rfl)))

/-- Flipping the bipartition reverses every directed dual arc. -/
def reverseMainOrientation (P : Bipartition G) : Bipartition G where
  part x := !P.part x
  cross x y h := by rw [P.cross _ _ h]

@[simp] theorem reverseMain_tail (P : Bipartition G) (e : Edge G) :
    tail (reverseMainOrientation P) e = head P e := by
  cases h : P.part (src G e) <;> simp [tail,head,reverseMainOrientation,h]

@[simp] theorem reverseMain_head (P : Bipartition G) (e : Edge G) :
    head (reverseMainOrientation P) e = tail P e := by
  cases h : P.part (src G e) <;> simp [tail,head,reverseMainOrientation,h]

/-- Orient all dual arcs in increasing cyclic color order. The source
heights may still use the original bipartition. -/
theorem increasing_main_orientation (P : Bipartition G)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e)) :
    ∃ Q : Bipartition G, (Q = P ∨ Q = reverseMainOrientation P) ∧
      ∀ e, c (head Q e) = c (tail Q e) + 1 := by
  classical
  by_cases has : Nonempty (Edge G)
  · obtain ⟨e⟩ := has
    have ne : c (head P e) ≠ c (tail P e) := by
      cases h : P.part (src G e)
      · simpa [tail,head,h] using (proper e).symm
      · simpa [tail,head,h] using proper e
    have either : ∀ a b : ZMod 3, a ≠ b → a-b = 1 ∨ a-b = -1 := by decide
    rcases either _ _ ne with eq|eq
    · refine ⟨P,Or.inl rfl,fun d => ?_⟩
      have hd := (main_color_step P c proper d e).trans eq
      exact sub_eq_iff_eq_add.mp hd |>.trans (add_comm _ _)
    · refine ⟨reverseMainOrientation P,Or.inr rfl,fun d => ?_⟩
      have hd := (main_color_step P c proper d e).trans eq
      have rev : c (tail P d) - c (head P d) = 1 := by
        rw [←neg_sub,hd,neg_neg]
      simpa [add_comm] using sub_eq_iff_eq_add.mp rev
  · exact ⟨P,Or.inl rfl,fun e => (has ⟨e⟩).elim⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.main_color_step
#print axioms HeZhang.FacialMap.Sphere.Branch330.increasing_main_orientation
