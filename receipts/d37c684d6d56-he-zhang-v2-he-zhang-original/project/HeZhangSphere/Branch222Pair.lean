import HeZhangSphere.Branch222Arms

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G)

def combine (q f g : Fin n → ℚ) (v : Fin n) := f v + g v - q v

theorem combine_load (q f g : Fin n → ℚ) (e : Edge G) :
    load P (combine q f g) e = load P f e + load P g e - load P q e := by
  unfold load combine; split <;> ring

theorem combine_occupancy (q f g : Fin n → ℚ) (t : Face G) :
    occupancyQ P (combine q f g) t = occupancyQ P f t + occupancyQ P g t - occupancyQ P q t := by
  have eq (v : Fin n) : signedValue P (combine q f g) v =
      signedValue P f v + signedValue P g v - signedValue P q v := by
    cases h : P.part v <;> simp [signedValue,combine,h] <;> ring
  have lin (l : List (Fin n)) :
      (l.map (signedValue P (combine q f g))).sum =
      (l.map (signedValue P f)).sum + (l.map (signedValue P g)).sum - (l.map (signedValue P q)).sum := by
    induction l with
    | nil => simp
    | cons v l ih => simp only [List.map_cons,List.sum_cons,eq,ih]; ring
  exact lin t.val

theorem combine_card {q f g : Fin n → ℚ} (old : Binary P q) (bf : Binary P f) (bg : Binary P g)
    (bin : Binary P (combine q f g)) (fc : (support P f).card = (support P q).card)
    (gc : (support P g).card = (support P q).card) : (support P (combine q f g)).card = (support P q).card := by
  have eq := congrArg (fun k : Edge G → ℚ => ∑ e, k e) (funext (combine_load P q f g))
  dsimp only at eq
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,mass_eq_card P old,mass_eq_card P bf,
    mass_eq_card P bg,mass_eq_card P bin,fc,gc] at eq
  exact_mod_cast (show ((support P (combine q f g)).card : ℚ) = (support P q).card by linarith)

variable (r : Face G) (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
include proper in
/-- Two differently colored inward arms may be pushed simultaneously. The
proof derives disjoint moved centers from their colors. Edges joining the
two moved sets keep their original loads. -/
theorem pair_strands {s t p u : Face G} (a : Strand P r s (corner p)) (b : Strand P r t (corner u))
    (diff : c s ≠ c t) :
    ∃ h : Fin n → ℚ, Binary P h ∧ (support P h).card = (support P (initial P r)).card ∧
      (∀ x, level P r x < min (height P r (corner s)/6) (height P r (corner t)/6) → h x = initial P r x) ∧
      ∀ j, occupancyQ P h j = arity P r j +
        (if j = p then 1 else 0) + (if j = u then 1 else 0) -
        (if j = s then 1 else 0) - (if j = t then 1 else 0) := by
  let q := initial P r
  have old : Binary P q := by intro e; unfold q initial; rw [height_load]; split <;> simp
  obtain ⟨f,bf,fc,lf,mf,of'⟩ := repair_colored P r c proper a
  obtain ⟨g,bg,gc,lg,mg,og⟩ := repair_colored P r c proper b
  have point (x) : (f x = q x ∧ g x = q x) ∨ (f x = q x - 1 ∧ g x = q x) ∨
      (f x = q x ∧ g x = q x - 1) := by
    rcases mf x with f|⟨f,v⟩ <;> rcases mg x with g|⟨g,w⟩
    · exact .inl ⟨f,g⟩
    · exact .inr (.inr ⟨f,g⟩)
    · exact .inr (.inl ⟨f,g⟩)
    · exact False.elim (diff (color_exclusive P r c proper v w))
  have gap (x y) : combine q f g x - combine q f g y = f x - f y ∨
      combine q f g x - combine q f g y = g x - g y ∨
      combine q f g x - combine q f g y = q x - q y := by
    unfold combine
    rcases point x with ⟨fx,gx⟩|⟨fx,gx⟩|⟨fx,gx⟩ <;>
      rcases point y with ⟨fy,gy⟩|⟨fy,gy⟩|⟨fy,gy⟩ <;>
      simp only [fx,gx,fy,gy] <;> first | left; ring1 | right; left; ring1 | right; right; ring1
  have bin : Binary P (combine q f g) := by
    intro e
    have F := bf e; have B := bg e; have Q := old e
    cases col : P.part (src G e) <;> simp only [load,col,Bool.false_eq_true,if_false,if_true] at *
    · rcases gap (src G e) (dst G e) with h|h|h <;> rwa [h]
    · rcases gap (dst G e) (src G e) with h|h|h <;> rwa [h]
  refine ⟨_,bin,combine_card P old bf bg bin fc gc,?_,?_⟩
  · intro x hx
    obtain ⟨hs,ht⟩ := lt_min_iff.mp hx
    simp [combine,q,lf x hs,lg x ht]
  · intro j
    rw [combine_occupancy,of',og,show occupancyQ P q j = _ from initial_occ P r j]
    ring

#print axioms pair_strands
end HeZhang.FacialMap.Sphere.Branch222
