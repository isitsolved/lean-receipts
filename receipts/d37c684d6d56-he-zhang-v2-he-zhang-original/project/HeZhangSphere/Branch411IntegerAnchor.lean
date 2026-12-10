import HeZhangSphere.Branch411Integer
import HeZhangSphere.Branch411Adjacent

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An integral repaired potential with one hole can be anchored there
when the original peak star is preserved. Any residual cut is a bond
of a single nonnegative integer level of the potential before anchoring. -/
theorem anchor_integer_repair {p : Face G} {f : Fin n → ℚ}
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (pr : p ≠ r) (same : c p = c r) (peak : arity P r p = 0)
    (bin : Binary P f) (profile : ∀ g, occupancyQ P f g = if g = p then 0 else 1)
    (integral : ∀ x, ∃ m : ℕ, f x = (m : ℚ))
    (star : ∀ x ∈ p.val, ∀ e : Edge G, atVertex x e → load P f e = load P (initial P r) e) :
    ∃ x ∈ p.val, P.part x = false ∧
      let F := anchorPotential P f x
      let U := support P F
      U.card = (support P f).card + 2 ∧ (∀ g, 1 ≤ occupancyQ P F g) ∧
      (∃ e : Edge G, atVertex x e ∧ load P F e = 2) ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (k : ℕ),
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧ Strict s (s p) x ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) ∧
        ∀ b, charge P s b = 0) := by
  classical
  obtain ⟨x,a,d,b,xp,black,xa,xd,xb,base,ma,md,ad,_⟩ := Branch600.peak_anchor P r c proper pr same peak
  let F := anchorPotential P f x
  let U := support P F
  have nn (e) : 0 ≤ load P f e := by rcases bin e with h|h <;> rw [h] <;> decide
  have keep {e} (he : atVertex x e) : load P f e = if selected P r e then 1 else 0 :=
    (star x xp e he).trans (height_load P r e)
  have test {e} (he : atVertex x e) : e ∈ support P f ↔ e ∈ Finset.univ.filter (selected P r) := by
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,keep he]
    split <;> simp_all
  have sz := attach_star P (nn) xa xd xb (fun h => ma ((test xa).mp h))
    (fun h => md ((test xd).mp h)) ((test xb).mpr base) ad
  have count : U.card = (support P f).card + 2 := by
    have missingA : a ∉ support P f := fun h => ma ((test xa).mp h)
    have missingD : d ∉ support P f := fun h => md ((test xd).mp h)
    have outer : a ∉ insert d (support P f) := by simp [ad,missingA]
    change support P F = insert a (insert d (support P f)) at sz
    change (support P F).card = _
    rw [sz,Finset.card_insert_of_not_mem outer,Finset.card_insert_of_not_mem missingD]
  have grow (e) : load P f e ≤ load P F e := by simp only [F,anchor_load]; split <;> linarith
  have double : load P F b = 2 := by
    rw [show F = _ from rfl,anchor_load,if_pos xb,keep xb,if_pos (Finset.mem_filter.mp base).2]
    norm_num
  refine ⟨x,xp,black,count,?_,⟨b,xb,double⟩,?_⟩
  · intro g
    change 1 ≤ occupancyQ P F g
    rw [Branch222.anchor_occupancy,profile]
    by_cases h : g = p
    · simp [h,xp]
    · simp only [if_neg h]; split <;> norm_num
  · intro fail
    obtain ⟨s,h,yes,no,ct,cf,cut,zero⟩ := level_bond_of_not_forcing P F (fun e => (nn e).trans (grow e)) fail
    have sealed (e) (he : e ∈ U) : s (left G e) = s (right G e) := by
      apply Classical.byContradiction
      intro diff
      have pos : 0 < load P F e := (Finset.mem_filter.mp he).2
      obtain ⟨ha,hb⟩ := cut e diff
      unfold load at pos
      rw [ha,hb] at pos
      split at pos <;> linarith
    have all (e) (he : atVertex x e) : e ∈ U := Finset.mem_filter.mpr
      ⟨by simp,by rw [show F = _ from rfl,anchor_load,if_pos he]; linarith [nn e]⟩
    have closed (e : Edge G) (he : e ∈ U) (ht : s (tail P e) = true) : s (head P e) = true := by
      have eq := sealed e he
      cases cb : P.part (src G e) <;> simp only [tail,head,cb,if_true,if_false,Bool.false_eq_true] at ht ⊢
      · simpa only [eq] using ht
      · simpa only [←eq] using ht
    have strict := sealed_star P closed all xp
    have unchanged (e) (ne : s (left G e) ≠ s (right G e)) : f (src G e) = h ∧ f (dst G e) = h := by
      have away : ¬atVertex x e := fun inc => ne (sealed e (all e inc))
      obtain ⟨a,b⟩ := cut e ne
      have sa : src G e ≠ x := fun eq => away (Or.inl eq)
      have sb : dst G e ≠ x := fun eq => away (Or.inr eq)
      simpa [F,anchorPotential,sa,sb] using And.intro a b
    obtain ⟨e,ne⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
      apply Classical.byContradiction
      intro missing
      have same (e : Edge G) : s (left G e) = s (right G e) :=
        Classical.byContradiction (fun diff => missing ⟨e,diff⟩)
      obtain ⟨a,ha⟩ := yes
      obtain ⟨b,hb⟩ := no
      have := dual_connected G s same a b
      simp [ha,hb] at this
    obtain ⟨k,eq⟩ := integral (src G e)
    have val : h = (k : ℚ) := (unchanged e ne).1.symm.trans eq
    exact ⟨s,k,yes,no,ct,cf,sealed,strict,fun e ne => by simpa only [←val] using unchanged e ne,zero⟩

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem two_integer_anchored (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t) :
    ∃ (p : Face G) (f : Fin n → ℚ) (x : Fin n), p.val ∈ A ∧ p ≠ r ∧ x ∈ p.val ∧ P.part x = false ∧
      let F := anchorPotential P f x
      let U := support P F
      U.card = 2*A.length+B.length ∧ (∀ g, 1 ≤ occupancyQ P F g) ∧
      (∃ e : Edge G, atVertex x e ∧ load P F e = 2) ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (k : ℕ),
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧ Strict s (s p) x ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) ∧
        ∀ b, charge P s b = 0) := by
  have construction : ∃ (f : Fin n → ℚ) (p : Face G), Binary P f ∧
      (support P f).card + 2 = 2*A.length+B.length ∧
      p.val ∈ A ∧ p ≠ r ∧ arity P r p = 0 ∧
      (∀ g, occupancyQ P f g = if g = p then 0 else 1) ∧
      (∀ x, ∃ m : ℕ, f x = (m : ℚ)) ∧
      (∀ x ∈ p.val, ∀ e : Edge G, atVertex x e → load P f e = load P (initial P r) e) := by
    rcases le_total (height P r (corner q)) (height P r (corner t)) with h|h
    · exact ordered_pair P r part ac bc cc qa qb qc ra sq qs ts qt h
    · exact ordered_pair P r part ac bc cc qa qb qc ra sq ts qs qt.symm h
  obtain ⟨f,p,bin,budget,pa,pr,p0,profile,integer,star⟩ := construction
  obtain ⟨x,xp,black,size,covered,base,cut⟩ := anchor_integer_repair P r (classColor A B)
    (classColor_proper part ac bc cc) pr (by simp [classColor,pa,ra]) p0 bin profile integer star
  exact ⟨p,f,x,pa,pr,xp,black,size.trans budget,covered,base,cut⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.anchor_integer_repair
#print axioms HeZhang.FacialMap.Sphere.Branch411.two_integer_anchored
