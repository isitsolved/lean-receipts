import Exception
import GOrder
import Order

/-! An order bound for p ≥ 2 and the bridge to the triangle-free case.
In the small-union case we can dominate arbitrary pairs, so the only
additional task for an odd remainder of size ≥3 is to find one triple. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

/-- Use the complement on a neighbourhood to find a large union. -/
theorem largeUnion {p d a : Nat} (lo : G.Low allV d) (lt : p*(a-1) < d)
    (cap : G.CapClique allV (p+1)) (x : α) :
    ∃ y, x ≠ y ∧ d+a ≤ G.c (allV ∩ₛ G.taken (two x y)) := by
  let Y := G.nb allV x
  have dy : d ≤ G.c Y := lo trivial
  have ex : ∃ y, Y y ∧ a ≤ G.c (G.opp.ball Y y) := by
    apply Classical.byContradiction; intro no
    have lim : ∀ y, Y y → G.opp.c (G.opp.ball Y y) ≤ a-1 := by
      intro y hy
      have h : ¬a ≤ G.c (G.opp.ball Y y) := fun h => no ⟨y,hy,h⟩
      change G.c (G.opp.ball Y y) ≤ a-1; omega
    obtain ⟨I,i,si,b⟩ := G.opp.easyPack Y lim
    change G.c Y ≤ G.c I * (a-1) at b
    have := Nat.mul_le_mul_right (a-1) (G.stableBound cap i si); omega
  obtain ⟨y,yh,c⟩ := ex
  refine ⟨y,G.ne yh.2,?_⟩
  have s : G.nb allV y ⊑ (allV ∩ₛ G.taken (two x y)) :=
    fun _ h => ⟨trivial,y,Or.inr rfl,Or.inr h.2⟩
  have t : G.opp.ball Y y ⊑ (allV ∩ₛ G.taken (two x y)) :=
    fun _ h => ⟨trivial,x,Or.inl rfl,Or.inr h.1.2⟩
  have b := G.disle s t (by
    rintro z h ⟨_,e|e⟩
    · subst z; exact G.irr y h.2
    · exact e.2 h.2)
  have : d ≤ G.c (G.nb allV y) := lo trivial; omega

/-- With a surplus vertex of coverage the completion charge is paid. -/
theorem surplus {d a : Nat} (lo : G.Low allV d) (hd : 2 ≤ d) (ha : a ≤ d)
    {I : S α} (sz : G.c I = 2) (big : d+a+1 ≤ G.c (allV ∩ₛ G.taken I)) :
    ∃ D, G.Dom allV D ∧ 2*G.c D + (d+a) ≤ G.c allV + 4 := by
  obtain ⟨D,t,dom,_,cost,pay⟩ := G.complete lo (I:=I) (fun _ _ => trivial)
  refine ⟨D,dom,?_⟩
  by_cases low : t ≤ 1
  · omega
  have p := Nat.mul_le_mul_left (t-2) hd
  rw [Nat.sub_mul,Nat.sub_mul] at p
  have := Nat.mul_le_mul_right d (show 2 ≤ t by omega); omega

/-- An odd induced subgraph cannot be 1-regular. -/
theorem oddDefect {R : S α} (odd : G.c R % 2 ≠ 0)
    (small : ∀ z, G.c (R ∩ₛ G.sees z) ≤ 2) : ∃ z, R z ∧ G.c (R ∩ₛ G.sees z) ≤ 1 := by
  apply Classical.byContradiction; intro no
  have reg : ∀ z, R z → G.degree R z = 1 := by
    intro z rz
    have h : ¬ G.c (G.ball R z) ≤ 1 := fun b => no ⟨z,rz,b⟩
    have b : G.c (G.ball R z) ≤ 2 := small z
    rw [G.ballCard rz] at h b; omega
  have b := G.regularEven reg; rw [Nat.mul_one] at b; exact odd b

/-- The deficient column makes the incidence inequality strict. -/
theorem tripleOrStrict {R I : S α} {d : Nat} (lo : G.Low allV d)
    (odd : G.c R % 2 ≠ 0) (away : ∀ x, R x → ¬G.taken I x)
    (small : ∀ z, G.c (R ∩ₛ G.sees z) ≤ 2) : G.c R * (d+1) + 1 ≤ G.c (allV ∖ₛ I) * 2 := by
  obtain ⟨z,rz,bz⟩ := G.oddDefect odd small
  let B := fun x y => R x ∧ G.sees y x
  have left : G.total (wt R (d+1)) ≤ G.total (fun x => G.c (B x)) := by
    apply G.totLe; intro x; by_cases rx : R x
    · rw [point x rx]
      have b := G.up (A:=G.nb allV x) (B:=B x) (x:=x)
        (fun _ h => ⟨rx,Or.inr (G.sym h.2)⟩) (fun h => G.irr x h.2) ⟨rx,Or.inl rfl⟩
      have : d ≤ G.c (G.nb allV x) := lo trivial; omega
    · simp [wt,rx]
  have right : G.total (fun y => G.c (fun x => B x y) + wt (one z) 1 y) ≤
      G.total (wt (allV ∖ₛ I) 2) := by
    apply G.totLe; intro y
    by_cases eq : y=z
    · subst y
      have nz : (allV ∖ₛ I) z := ⟨trivial,fun h => away z rz (G.self h)⟩
      rw [point z (show one z z from rfl),point z nz]
      change G.c (R ∩ₛ G.sees z) + 1 ≤ 2; omega
    have zeroW : wt (one z) 1 y = 0 := if_neg (show ¬one z y from eq)
    rw [zeroW,Nat.add_zero]
    by_cases iy : I y
    · rw [G.zero (fun x b => away x b.1 ⟨y,iy,b.2⟩)]; exact Nat.zero_le _
    · rw [point y (show (allV ∖ₛ I) y from ⟨trivial,iy⟩)]; exact small y
  rw [G.totWt,G.flip B] at left
  rw [G.totAdd,G.totWt,G.onec,G.totWt] at right; omega

theorem findTriple {R I : S α} {d a : Nat} (lo : G.Low allV d) (hd : 2 ≤ d) (ha : 2*a ≤ d+1)
    (sz : G.c I = 2) (order : G.c allV = d+a+G.c R) (many : 3 ≤ G.c R)
    (odd : G.c R % 2 ≠ 0) (away : ∀ x, R x → ¬G.taken I x) :
    ∃ z, 3 ≤ G.c (R ∩ₛ G.sees z) := by
  apply Classical.byContradiction; intro no
  have small : ∀ z, G.c (R ∩ₛ G.sees z) ≤ 2 := fun z => Nat.le_of_not_gt (fun h => no ⟨z,h⟩)
  have h := G.tripleOrStrict lo odd away small
  have part := G.sumdiff (A:=allV) (B:=I) (fun _ _ => trivial)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hrd := Nat.mul_le_mul_left (G.c R) (show 1 ≤ d by omega)
  rw [Nat.mul_one] at hrd
  have r := Nat.mul_le_mul_right (d-1) many
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at r; omega

/-- Order inequality with the full, unrounded charge d+a. -/
theorem uniformOrder {p d a : Nat} (ne : ∃ x : α, allV x) (lo : G.Low allV d)
    (hd : 2 ≤ d) (hp : 2 ≤ p) (lt : p*(a-1) < d) (cap : G.CapClique allV (p+1)) :
    ∃ D, G.Dom allV D ∧ 2*G.c D + (d+a) ≤ G.c allV + 4 := by
  have h := Nat.mul_le_mul_right (a-1) hp
  have ha : 2*a ≤ d+1 := by omega
  by_cases big : ∃ I, G.c I = 2 ∧ d+a+1 ≤ G.c (allV ∩ₛ G.taken I)
  · obtain ⟨I,sz,b⟩ := big; exact G.surplus lo hd (by omega) sz b
  have small : ∀ I, G.c I = 2 → G.c (allV ∩ₛ G.taken I) ≤ d+a := by
    intro I i; exact Nat.le_of_not_gt (fun h => big ⟨I,i,h⟩)
  have rich := G.rich lo (by intro I _ k; have := small I k; omega)
  obtain ⟨x,_⟩ := ne
  obtain ⟨y,xy,b⟩ := G.largeUnion lo lt cap x
  let I := two x y
  let R := allV ∖ₛ G.taken I
  have sz : G.c I = 2 := G.twoc xy
  have eq := small I sz
  have order : G.c allV = d+a+G.c R := by
    have p := G.part allV (G.taken I)
    change d+a ≤ G.c (allV ∩ₛ G.taken I) at b
    unfold R; omega
  have sub : R ⊑ allV := fun _ _ => trivial
  have dom : G.Dom (allV ∖ₛ R) I := fun _ a => Classical.byContradiction (fun n => a.2 ⟨trivial,n⟩)
  by_cases ev : G.c R % 2 = 0
  · obtain ⟨F,f,c⟩ := G.double rich R sub
    refine ⟨I ∪ₛ F,?_,by have := G.bound I F; omega⟩
    intro t vt; by_cases r : R t
    · exact G.domR (f r)
    · exact G.domL (dom ⟨vt,r⟩)
  by_cases many : 3 ≤ G.c R
  · obtain ⟨z,bz⟩ := G.findTriple lo hd ha sz order many ev (fun _ q => q.2)
    obtain ⟨D,g,c⟩ := G.ext3 rich sub dom bz
    exact ⟨D,g,by omega⟩
  obtain ⟨D,g,c⟩ := G.exceptional ⟨x,trivial⟩ lo hp lt cap (by omega)
  exact ⟨D,g,by omega⟩

/-- A two-vertex clique bound implies the triangle-free predicate. -/
theorem capTwo (cap : G.CapClique allV 2) : G.TF := by
  intro x y z xy yz zx
  have cl : G.Clique (two x y) := by
    rintro u v (rfl|rfl) (rfl|rfl) ne
    · exact False.elim (ne rfl)
    · exact xy
    · exact G.sym xy
    · exact False.elim (ne rfl)
  have yes : ∀ w, two x y w → G.E z w := by
    rintro w (rfl|rfl); exact zx; exact G.sym yz
  have h := cap _ (fun _ _ => trivial) (G.clqIns cl yes)
  have zn : ¬two x y z := fun e => G.irr z (yes z e)
  rw [G.grow zn,G.twoc (G.ne xy)] at h; omega
end
end DMatch.Graph
