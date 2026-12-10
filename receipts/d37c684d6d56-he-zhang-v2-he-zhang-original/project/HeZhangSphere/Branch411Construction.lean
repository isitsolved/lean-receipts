import HeZhangSphere.Branch411Routes
import HeZhangSphere.Branch411Perimeter

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- No auxiliary input: a real root, a real anchor, the exact requested
cardinality, and an obstruction of width at most six for this same set. -/
theorem exact_root_candidate :
    ∃ (P : Bipartition G) (r : Face G) (U : Finset (Edge G)), r.val ∈ A ∧ r.val.length = 4 ∧
      U.card = 2*A.length+B.length ∧
      (∃ x ∈ r.val, ∃ a d base : Edge G, base ∈ U ∧ a ∈ U ∧ d ∈ U ∧ a ≠ d ∧ atVertex x a ∧
        atVertex x d ∧ atVertex x base ∧ selected P r base ∧ ¬selected P r a ∧ ¬selected P r d) ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (k : Nat),
        (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
        ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
        (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) ∧
        BoundaryAt s (level P r) k ∧ boundaryLength (G := G) (highShore P r s k) ≤ 6 ∧ ∀ b, charge P s b = 0) := by
  obtain ⟨P,r,U,ra,sq,cost,anchor,obst⟩ := anchored_candidate part ac bc cc qa qb qc
  have exactSize := (exact_point_profile P r part ac bc cc qa qb qc ra sq).1
  exact ⟨P,r,U,ra,sq,by omega,anchor,obst⟩

/-- Fully covered double-ray candidate: only intermediate levels with
perimeter exactly six or nine remain. The initial and terminal bands and
both exterior height ranges are excluded for either transmitted ray. -/
theorem double_middle_candidate (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t z w} (saddle : 2 ≤ arity P r t) (wa : LowWedge P r t z) (wb : LowWedge P r t w) (ne : z ≠ w) :
    ∃ (k : ℕ) (f : Fin n → ℚ) (p : Face G) (x : Fin n), Repaired P r k t f ∧
      p.val ∈ A ∧ p ≠ r ∧ x ∈ p.val ∧ (∀ g, occupancyQ P f g = if g = p then 0 else 1) ∧
      let U := support P (anchorPotential P f x)
      U.card = 2*A.length+B.length ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (h : ℕ),
        0 < h ∧ 6*h < height P r (corner t) ∧ (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ)) ∧
        (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s h v = true) ∧
        boundaryLength (G := G) (repairedHigh r f s h) = boundaryLength (G := G) (highShore P r s h) ∧
        (boundaryLength (G := G) (highShore P r s h) = 6 ∨ boundaryLength (G := G) (highShore P r s h) = 9) ∧
        ∀ b, charge P s b = 0) := by
  obtain ⟨k,f,p,x,rep,pa,pr,xp,prof,size,obs⟩ :=
    double_failure_below P r part ac bc cc qa qb qc ra sq saddle wa wb ne
  refine ⟨k,f,p,x,rep,pa,pr,xp,prof,size,?_⟩
  intro fail
  obtain ⟨s,h,short,yes,no,ct,cf,sealed,cut,faces,gt,le,zero⟩ := obs fail
  have pos : 0 < k := by
    cases rep with
    | root => simp [arity,lows,below,root_height] at saddle
    | extend => omega
  have hpos : 0 < h := by
    cases h with
    | zero => exact False.elim (rep.no_zero_cut P r pos sq s yes no (by simpa using cut))
    | succ => omega
  obtain ⟨same,div⟩ := rep.perimeter P r s h cut
  obtain ⟨d,ed⟩ := div
  exact ⟨s,h,hpos,short,yes,no,ct,cf,sealed,cut,faces,same,by omega,zero⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.exact_root_candidate
#print axioms HeZhang.FacialMap.Sphere.Branch411.double_middle_candidate
