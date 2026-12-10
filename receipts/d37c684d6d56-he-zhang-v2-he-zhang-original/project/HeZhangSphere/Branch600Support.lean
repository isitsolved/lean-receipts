import HeZhangSphere.Branch600Assembly
import HeZhangSphere.Branch411Saddle
import HeZhangSphere.Branch222Common

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem attach_star {f : Fin n → ℚ} (nn : ∀ e, 0 ≤ load P f e)
    {x : Fin n} {a d b : Edge G} (xa : atVertex x a) (xd : atVertex x d) (xb : atVertex x b)
    (ma : a ∉ supp P f) (md : d ∉ supp P f) (base : b ∈ supp P f) (ad : a ≠ d) :
    supp P (anchorPotential P f x) = insert a (insert d (supp P f)) := by
  classical
  let star := Finset.univ.filter (atVertex (G := G) x)
  have sub : ({a,d,b} : Finset (Edge G)) ⊆ star := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp_all [star]
  have ab : a ≠ b := fun h => ma (h ▸ base)
  have db : d ≠ b := fun h => md (h ▸ base)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [show star.card = 3 from Branch411.star_size x]
    simp [ad,ab,db])
  ext e
  by_cases h : atVertex x e
  · have mem : e ∈ star := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have cases : e = a ∨ e = d ∨ e = b := by simpa [←eq] using mem
    have pos : e ∈ supp P (anchorPotential P f x) := by
      simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,anchor_load,if_pos h]
      linarith [nn e]
    simp only [pos,true_iff,Finset.mem_insert]
    exact cases.imp id (Or.imp id (fun (eq : e = b) => eq ▸ base))
  · simp [supp,anchor_load,h,show e ≠ a from fun eq => h (eq ▸ xa),
      show e ≠ d from fun eq => h (eq ▸ xd)]

structure Anchored (p : Face G) (f : Fin n → ℚ) (x y : Fin n) : Prop where
  layers : LayerRepair P r f p
  rootVertex : x ∈ r.val
  peakVertex : y ∈ p.val
  rootWhite : P.part x = true
  peakBlack : P.part y = false
  peakBase : ∃ e : Edge G, atVertex y e ∧ 0 < load P f e

def anchoredPotential (f : Fin n → ℚ) (x y : Fin n) :=
  anchorPotential P (anchorPotential P f x) y

theorem Anchored.positive {p f x y} (a : Anchored P r p f x y) (e : Edge G) :
    0 ≤ load P (anchoredPotential P f x y) e := by
  unfold anchoredPotential
  simp only [anchor_load]
  rcases a.layers.binary e with h|h <;> rw [h] <;> positivity

theorem Anchored.covered {p f x y} (a : Anchored P r p f x y) (g : Face G) :
    1 ≤ occupancyQ P (anchoredPotential P f x y) g := by
  unfold anchoredPotential
  simp only [Branch222.anchor_occupancy,a.layers.regular]
  by_cases gr : g = r
  · subst g; simp [a.rootVertex]; positivity
  by_cases gp : g = p
  · subst g; simp [a.peakVertex]; positivity
  simp only [gr,gp,or_self,if_false]
  split_ifs <;> norm_num

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)

include part ac bc cc qa qb qc in
theorem anchored_support :
    ∃ (P : Bipartition G) (r p : Face G) (f : Fin n → ℚ) (x y : Fin n),
      r.val ∈ A ∧ r.val.length = 4 ∧ p.val ∈ A ∧ Anchored P r p f x y ∧
      (supp P (anchoredPotential P f x y)).card = 2*A.length+B.length := by
  classical
  obtain ⟨P⟩ := bipartition G
  obtain ⟨_,_,_,r,ra,sq⟩ := quota_geometry part ac bc cc qa qb qc
  obtain ⟨p,pa,f,rep⟩ := repaired_layers P r part ac bc cc qa qb qc ra sq
  obtain ⟨x,a,d,b,xr,white,xa,xd,xb,base,ma,md,ad,_⟩ := square_anchor P r sq
  obtain ⟨y,i,j,t,yp,black,yi,yj,yt,bt,mi,mj,ij,ip,ip',jp,jp'⟩ :=
    peak_anchor P r (classColor A B) (classColor_proper part ac bc cc) rep.peak.1
      (by simp [classColor,pa,ra]) rep.peak.2
  let F := anchorPotential P f x
  have nn (e) : 0 ≤ load P f e := by rcases rep.binary e with h|h <;> simp [h]
  have nn' (e) : 0 ≤ load P F e := by simp only [F,anchor_load]; split <;> linarith [nn e]
  have keep {v : Fin n} {e : Edge G} (inc : atVertex v e) (mem : v ∈ r.val ∨ v ∈ p.val) :
      e ∈ supp P f ↔ e ∈ Finset.univ.filter (selected P r) := by
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,rep.anchors e ⟨v,inc,mem⟩,initial,height_load]
    change 0 < load P (fun v => (level P r v : ℚ)) e ↔ _
    rw [height_load]; split <;> simp_all
  have xout : x ∉ p.val := fun h => rep.peak.1 (Subtype.ext (common_vertex_unique (cover_separates ac) pa ra h xr))
  have outside {e : Edge G} (src : src G e ∈ p.val) (dst : dst G e ∈ p.val) : ¬atVertex x e := by
    rintro (h|h) <;> exact xout (by simpa [←h] using ‹_›)
  have avoid {e : Edge G} (out : ¬atVertex x e) (inc : atVertex y e)
      (blank : e ∉ Finset.univ.filter (selected P r)) : e ∉ supp P F := by
    have empty := (keep inc (Or.inr yp)).not.mpr blank
    simpa [supp,F,anchor_load,out] using empty
  have ti : t ∈ supp P F := by
    have pos : 0 < load P f t := (Finset.mem_filter.mp ((keep yt (Or.inr yp)).mpr bt)).2
    simp only [supp,F,Finset.mem_filter,Finset.mem_univ,true_and,anchor_load]
    positivity
  have A0 := (keep xa (Or.inl xr)).not.mpr ma
  have D0 := (keep xd (Or.inl xr)).not.mpr md
  have I0 := avoid (outside ip ip') yi mi
  have J0 := avoid (outside jp jp') yj mj
  have first : supp P F = _ := attach_star P nn xa xd xb A0 D0 ((keep xb (Or.inl xr)).mpr base) ad
  have second := attach_star P nn' yi yj yt I0 J0 ti ij
  have size := (peak_quota P r part ac bc cc qa qb qc ra sq).2.2.2
  have start : supp P (initial P r) = Finset.univ.filter (selected P r) := Branch222.initial_support P r
  refine ⟨P,r,p,f,x,y,ra,sq,pa,⟨rep,xr,yp,white,black,t,yt,(Finset.mem_filter.mp ((keep yt (Or.inr yp)).mpr bt)).2⟩,?_⟩
  change (supp P (anchorPotential P F y)).card = _
  rw [second,Finset.card_insert_of_not_mem (by simp [ij,I0]),Finset.card_insert_of_not_mem J0,
    first,Finset.card_insert_of_not_mem (by simp [ad,A0]),Finset.card_insert_of_not_mem D0,rep.size,start]
  omega

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.anchored_support
#print axioms HeZhang.FacialMap.Sphere.Branch600.Anchored.covered
