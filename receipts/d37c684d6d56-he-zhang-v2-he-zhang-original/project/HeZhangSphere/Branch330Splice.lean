import HeZhangSphere.Branch330Entrances
import HeZhangSphere.Branch330Inward

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem mass {f : Fin n → ℚ} (bin : Binary P f) :
    ∑ e, load P f e = ((supp P f).card : ℚ) := by
  have each (e : Edge G) : load P f e = if 0 < load P f e then 1 else 0 := by
    rcases bin e with z|z <;> simp [z]
  calc _ = ∑ e : Edge G, if 0 < load P f e then 1 else 0 := Finset.sum_congr rfl (fun e _ => each e)
       _ = _ := by simp [supp,Finset.sum_boole]

/-- The repairs on the source ray and on the upward arm have disjoint
modified edge sets, even when the two terminal levels are consecutive. -/
theorem join_repairs {u g p : Face G} {j f} (outer : Branch411.Repaired P r j u f)
    (arm : Strand P r g (corner p)) (rise : height P r (corner g) = height P r (corner u)+6) :
    ∃ high both : Fin n → ℚ, Binary P both ∧ (supp P both).card = (supp P (initial P r)).card ∧
      (∀ x, both x = f x + high x - initial P r x) ∧
      (∀ x, level P r x < height P r (corner g)/6 → high x = initial P r x) ∧
      Binary P high ∧ InwardBands P r high ∧ InwardUses P r g high ∧ InwardFirst P r g high ∧
      ∀ face, occupancyQ P high face = arity P r face + (if face = p then 1 else 0) - (if face = g then 1 else 0) := by
  obtain ⟨high,binary,cost,low,occ,bands,uses,first⟩ := strand_band_repair_anchored P r arm
  obtain ⟨outerCost,above,outerBin⟩ := outer.invariants P r
  let both x := f x + high x - initial P r x
  have linear (e : Edge G) : load P both e = load P f e + load P high e - load P (initial P r) e := by
    unfold load both
    split <;> ring
  have equal_load {a b : Fin n → ℚ} {e : Edge G} (a₁ : a (src G e) = b (src G e))
      (a₂ : a (dst G e) = b (dst G e)) : load P a e = load P b e := by simp [load,a₁,a₂]
  have disjoint (e : Edge G) : load P f e = load P (initial P r) e ∨
      load P high e = load P (initial P r) e := by
    have adj := adjacent G e.val
    change dst G e ∈ G.neighbors (src G e) at adj
    have gap : level P r (dst G e) ≤ level P r (src G e)+1 ∧
        level P r (src G e) ≤ level P r (dst G e)+1 := by
      cases col : P.part (src G e)
      · have := level_step r adj col; omega
      · have z : P.part (dst G e) = false := by simp [P.cross _ _ adj,col]
        have := level_step r (G.symmetric _ _ adj) z; omega
    by_cases h : height P r (corner u)/6 ≤ level P r (src G e) ∧ height P r (corner u)/6 ≤ level P r (dst G e)
    · exact Or.inl (equal_load (above _ h.1) (above _ h.2))
    · exact Or.inr (equal_load (low _ (by omega)) (low _ (by omega)))
  have bin : Binary P both := by
    intro e
    rw [linear]
    rcases disjoint e with eq|eq
    · rcases binary e with h|h <;> simp [eq,h]
    · rcases outerBin e with h|h <;> simp [eq,h]
  have start : Binary P (initial P r) := by
    intro e
    change load P (fun x => (level P r x : ℚ)) e = 0 ∨ _
    rw [height_load]
    by_cases h : selected P r e
    · right; change load P (fun x => (level P r x : ℚ)) e = 1; rw [height_load,if_pos h]
    · left; rw [if_neg h]
  have total : (∑ e, load P both e) = ∑ e, (load P f e + load P high e - load P (initial P r) e) := Finset.sum_congr rfl (fun e _ => linear e)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,mass P bin,mass P (show Binary P f from outerBin),
    mass P binary,mass P start] at total
  change (supp P f).card = (supp P (initial P r)).card at outerCost
  rw [outerCost,cost] at total
  refine ⟨high,both,bin,?_,fun _ => rfl,low,binary,bands,uses,first,occ⟩
  exact_mod_cast (by simpa using total : ((supp P both).card : ℚ) = ((supp P (initial P r)).card : ℚ))

/-- The complete outward vacancy transfer exists for both residues. -/
theorem root_to_third {u b} (h : Third P r u b) : ∃ j f, Branch411.Repaired P r j u f := by
  obtain ⟨_,_,_,_,_,k,p,x,arm,arr,_⟩ := third_terminal P r h
  obtain ⟨f,repair⟩ := Branch411.repair_arm P r arm
  exact ⟨k+1,_,repair.extend (arm.fan P r) arr⟩

theorem root_to_two_thirds {u b w t} (h : TwoThirds P r u b w t) :
    ∃ j f, Branch411.Repaired P r j u f := by
  obtain ⟨_,k,arm,_⟩ := two_thirds_trace P r h
  obtain ⟨f,repair⟩ := Branch411.repair_arm P r arm
  exact ⟨k,f,repair⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.join_repairs
#print axioms HeZhang.FacialMap.Sphere.Branch330.root_to_third
#print axioms HeZhang.FacialMap.Sphere.Branch330.root_to_two_thirds
