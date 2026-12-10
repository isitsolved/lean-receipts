import HeZhangSphere.Branch330MainPathColor
import HeZhangSphere.Branch330LayerDegree
import HeZhangSphere.Branch600Rim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- Take one integer cross-section of the support of a binary potential.
Its occupied edges remain in the original support. -/
theorem indicator_subsupport_of_binary
    (P : Bipartition G) {f : Fin n → ℚ} (bin : Binary P f) (k : ℤ) :
    let q := indicator (fun x => decide ((k : ℚ) ≤ f x))
    Binary P q ∧ supp P q ⊆ supp P f := by
  classical
  let q := indicator (fun x => decide ((k : ℚ) ≤ f x))
  have transition (x y : Fin n) (val : f x-f y = 0 ∨ f x-f y = 1) :
      q x-q y = 0 ∨ (q x-q y = 1 ∧ f x-f y = 1) := by
    rcases val with v|v
    · have eq : f x = f y := by linarith
      exact .inl (by simp [q,indicator,eq])
    by_cases hx : (k : ℚ) ≤ f x <;> by_cases hy : (k : ℚ) ≤ f y <;>
      simp [q,indicator,hx,hy,v] <;> linarith
  have one (e : Edge G) :
      load P q e = 0 ∨ (load P q e = 1 ∧ load P f e = 1) := by
    have orig := bin e
    cases c : P.part (src G e)
    · simpa [load,c] using transition (src G e) (dst G e) (by simpa [load,c] using orig)
    · simpa [load,c] using transition (dst G e) (src G e) (by simpa [load,c] using orig)
  refine ⟨fun e => (one e).imp id And.left,?_⟩
  intro e he
  have hi := (Finset.mem_filter.mp he).2
  have val := (one e).resolve_left (ne_of_gt hi)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [val.2]⟩

/-- A positive section of a binary potential cannot send its unique
outgoing arc to another section at a unit-occupied face. -/
theorem indicator_onto_next_arc (P Q : Bipartition G)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    {f : Fin n → ℚ} (bin : Binary P f) {g : Face G} (unit : occupancyQ P f g = 1)
    (k : ℤ) {a b : Edge G}
    (aPos : 0 < load P (indicator (fun x => decide ((k : ℚ) ≤ f x))) a)
    (bPos : 0 < load P f b) (ag : head Q a = g) (bg : tail Q b = g) :
    0 < load P (indicator (fun x => decide ((k : ℚ) ≤ f x))) b := by
  classical
  let fK := indicator (fun x => decide ((k : ℚ) ≤ f x))
  obtain ⟨qBin,sub⟩ := indicator_subsupport_of_binary P bin k
  have full (e₁ e₂ : Edge G) (p₁ : e₁ ∈ supp P f) (p₂ : e₂ ∈ supp P f)
      (q₁ : tail Q e₁ = g) (q₂ : tail Q e₂ = g) : e₁ = e₂ := by
    have totals := degree_eq_occupancy P f bin g
    have card (endpt : Edge G → Face G) (eq : (Finset.univ.filter
        (fun e => e ∈ supp P f ∧ endpt e = g)).card = 1) : ∀ e₁ e₂,
        e₁ ∈ supp P f → e₂ ∈ supp P f → endpt e₁ = g → endpt e₂ = g → e₁ = e₂ := by
      intro e₁ e₂ h₁ h₂ g₁ g₂
      exact Finset.card_le_one_iff.mp eq.le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,g₁⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂,g₂⟩)
    rw [unit] at totals
    rcases orient with h|h
    · subst Q
      exact card (tail P) (by exact_mod_cast totals.1) _ _ p₁ p₂ q₁ q₂
    · subst Q
      exact card (head P) (by exact_mod_cast totals.2) _ _ p₁ p₂
        (by simpa only [reverseMain_tail] using q₁) (by simpa only [reverseMain_tail] using q₂)
  have agree :
      (Finset.univ.filter (fun e => e ∈ supp P fK ∧ tail Q e = g)).card =
      (Finset.univ.filter (fun e => e ∈ supp P fK ∧ head Q e = g)).card := by
    have sums := degree_eq_occupancy P fK qBin g
    have eq := Nat.cast_injective (R := ℚ) (sums.1.trans sums.2.symm)
    rcases orient with rfl|rfl
    · exact eq
    · simpa using eq.symm
  have aMem : a ∈ supp P fK := Finset.mem_filter.mpr ⟨Finset.mem_univ _,aPos⟩
  have positive : 0 < (Finset.univ.filter (fun e => e ∈ supp P fK ∧ tail Q e = g)).card := by
    rw [agree]
    exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aMem,ag⟩⟩
  obtain ⟨e,mem⟩ := Finset.card_pos.mp positive
  obtain ⟨_,eMem,eg⟩ := Finset.mem_filter.mp mem
  have bMem : b ∈ supp P f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bPos⟩
  have eb := full e b (sub eMem) bMem eg bg
  exact (Finset.mem_filter.mp (eb ▸ eMem : b ∈ supp P fK)).2

/-- The unit support contains a return path after removing a positive
cycle edge. Edges in different integer sections can be removed
simultaneously without breaking this return path. -/
theorem return_path_in_integer_section (P Q : Bipartition G)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    {f : Fin n → ℚ} (bin : Binary P f) (k : ℤ) {a : Edge G}
    (hit : 0 < load P (indicator (fun x => decide ((k : ℚ) ≤ f x))) a) :
    Relation.ReflTransGen (fun u v : Face G => ∃ e : Edge G, e ≠ a ∧
      0 < load P (indicator (fun x => decide ((k : ℚ) ≤ f x))) e ∧ tail Q e = u ∧ head Q e = v)
      (head Q a) (tail Q a) := by
  classical
  let q := indicator (fun x => decide ((k : ℚ) ≤ f x))
  let U (u v : Face G) := ∃ e : Edge G, e ≠ a ∧ 0 < load P q e ∧ tail Q e = u ∧ head Q e = v
  let yes (g : Face G) := decide (Relation.ReflTransGen U (head Q a) g)
  obtain ⟨binary,_⟩ := indicator_subsupport_of_binary P bin k
  change Binary P q at binary
  have nn (e : Edge G) : 0 ≤ load P q e := by rcases binary e with h|h <;> simp [h]
  apply Classical.byContradiction
  intro blocked
  have closed (e : Edge G) (ep : 0 < load P q e) (hu : yes (tail Q e) = true) :
      yes (head Q e) = true := by
    have path : Relation.ReflTransGen U (head Q a) (tail Q e) := of_decide_eq_true hu
    by_cases ea : e = a
    · rw [ea] at path
      exact (blocked path).elim
    exact decide_eq_true (path.tail ⟨e,ea,ep,rfl,rfl⟩)
  have hitHead : yes (head Q a) = true := decide_eq_true Relation.ReflTransGen.refl
  have hitTail : yes (tail Q a) = true := by
    rcases orient with h|h
    · subst Q
      have eq := constant_on_support P q nn yes closed a hit
      exact eq.trans hitHead
    · subst Q
      let s (g : Face G) := !yes g
      have cp (e : Edge G) (ep : 0 < load P q e) (on : s (tail P e) = true) :
          s (head P e) = true := by
        cases ht : yes (head P e)
        · simp [s,ht]
        have h := closed e ep (by simpa using ht)
        have clash : yes (tail P e) = false := by simpa [s] using on
        have ht' : yes (tail P e) = true := by simpa using h
        rw [clash] at ht'
        contradiction
      have const := constant_on_support P q nn s cp a hit
      have eq : yes (tail P a) = yes (head P a) := Bool.not_inj const
      simpa only [reverseMain_tail] using eq.symm.trans
        (show yes (tail P a) = true from by simpa only [reverseMain_head] using hitHead)
  exact blocked (of_decide_eq_true hitTail)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.indicator_subsupport_of_binary
#print axioms HeZhang.FacialMap.Sphere.Branch330.indicator_onto_next_arc
#print axioms HeZhang.FacialMap.Sphere.Branch330.return_path_in_integer_section
