import Incidence

/-! A counting bound for a maximum independent set, with an explicit
exchange at a private neighbourhood. No colouring theorem is assumed. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def Stable (I : S α) := ∀ ⦃x y⦄, I x → I y → ¬ G.E x y
def Clique (C : S α) := ∀ ⦃x y⦄, C x → C y → x ≠ y → G.E x y
def High (U : S α) (k : Nat) := ∀ ⦃x⦄, U x → G.degree U x ≤ k
def CapClique (U : S α) (k : Nat) := ∀ C, C ⊑ U → G.Clique C → G.c C ≤ k
def ball (U : S α) (x : α) := U ∩ₛ G.sees x

theorem ballCard {U : S α} {x : α} (h : U x) : G.c (G.ball U x) = G.degree U x + 1 := by
  have e : G.ball U x = G.nb U x ∪ₛ one x := by
    funext y; apply propext; constructor
    · rintro ⟨u,eq|ey⟩; exact Or.inr eq; exact Or.inl ⟨u,ey⟩
    · rintro (z|z); exact ⟨z.1,Or.inr z.2⟩
      rw [show y=x from z]; exact ⟨h,Or.inl rfl⟩
  rw [e,G.grow (fun h => G.irr x h.2)]; rfl

theorem stabIns {I : S α} {x : α} (si : G.Stable I) (no : ∀ y, I y → ¬G.E x y) :
    G.Stable (I ∪ₛ one x) := by
  rintro u v (iu|eu) (iv|ev)
  · exact si iu iv
  · rw [show v=x from ev]; exact fun h => no u iu (G.sym h)
  · rw [show u=x from eu]; exact no v iv
  · rw [show u=x from eu, show v=x from ev]; exact G.irr x

theorem clqIns {I : S α} {x : α} (si : G.Clique I) (yes : ∀ y, I y → G.E x y) :
    G.Clique (I ∪ₛ one x) := by
  rintro u v (iu|eu) (iv|ev) ne
  · exact si iu iv ne
  · rw [show v=x from ev]; exact G.sym (yes u iu)
  · rw [show u=x from eu]; exact yes v iv
  · exact False.elim (ne (Eq.trans eu (Eq.symm ev)))

theorem maxStable (U : S α) : ∃ I, I ⊑ U ∧ G.Stable I ∧ G.Dom U I ∧
    ∀ J, J ⊑ U → G.Stable J → G.c J ≤ G.c I := by
  obtain ⟨I,⟨sub,si⟩,mx⟩ := maxBy (fun I => I ⊑ U ∧ G.Stable I) G.c
    ⟨noneV,fun _ h => False.elim h,fun _ _ h => False.elim h⟩ (G.c U) (fun _ h => G.mono h.1)
  refine ⟨I,sub,si,?_,fun J s j => mx J ⟨s,j⟩⟩
  intro x ux; apply Classical.byContradiction; intro bad
  have h : ¬ I x := fun i => bad (G.self i)
  have le := mx (I ∪ₛ one x) ⟨by
    rintro y (iy|e); exact sub iy; rw [show y=x from e]; exact ux,
    G.stabIns si (fun y iy e => bad ⟨y,iy,Or.inr (G.sym e)⟩)⟩
  rw [G.grow h] at le; omega

/-- Simple closed-neighbourhood counting, used before the exceptional case. -/
theorem easyPack (U : S α) {k : Nat} (ballBound : ∀ x, U x → G.c (G.ball U x) ≤ k) :
    ∃ I, I ⊑ U ∧ G.Stable I ∧ G.c U ≤ G.c I * k := by
  obtain ⟨I,s,t,dom,_⟩ := G.maxStable U
  let R := fun x y => U x ∧ I y ∧ G.sees y x
  have l : ∀ x, U x → 1 ≤ G.c (fun y => R x y) := by
    intro x ux; obtain ⟨y,iy,yx⟩ := dom ux
    exact G.pos (x:=y) ⟨ux,iy,yx⟩
  have h : ∀ y, G.c (fun x => R x y) ≤ wt I k y := by
    intro y; by_cases iy : I y
    · rw [point y iy]; exact Nat.le_trans (G.mono (fun _ a => ⟨a.1,a.2.2⟩)) (ballBound y (s iy))
    · rw [G.zero (fun _ a => iy a.2.1)]; exact Nat.zero_le _
  have a := G.incidence R l h; rw [Nat.mul_one] at a; exact ⟨I,s,t,a⟩

/-- If two private vertices of the same owner are nonadjacent, replace
that owner by both of them, contradicting maximal cardinality. -/
theorem privateClique {U I : S α} (s : I ⊑ U) (si : G.Stable I)
    (mx : ∀ J, J ⊑ U → G.Stable J → G.c J ≤ G.c I) {i : α} (hi : I i) :
    G.Clique (fun x => U x ∧ ∀ y, I y → G.sees y x → y = i) := by
  intro x y hx hy xy; apply Classical.byContradiction; intro ne
  let J := I ∖ₛ one i
  have j : G.Stable J := fun _ _ a b => si a.1 b.1
  have jx : ¬J x := fun a => a.2 (hx.2 x a.1 (Or.inl rfl))
  have jy : ¬(J ∪ₛ one x) y := by
    rintro (a|a); exact a.2 (hy.2 y a.1 (Or.inl rfl)); exact xy (Eq.symm a)
  have sx : G.Stable (J ∪ₛ one x) := G.stabIns j (fun z a e => a.2 (hx.2 z a.1 (Or.inr (G.sym e))))
  have sy : G.Stable (J ∪ₛ one x ∪ₛ one y) := by
    apply G.stabIns sx
    rintro z (a|a) e
    · exact a.2 (hy.2 z a.1 (Or.inr (G.sym e)))
    · rw [show z=x from a] at e; exact ne (G.sym e)
  have m := mx _ (by
    rintro z ((a|a)|a)
    · exact s a.1
    · rw [show z=x from a]; exact hx.1
    · rw [show z=y from a]; exact hy.1) sy
  rw [G.grow jy,G.grow jx] at m
  have t : G.c J + 1 = G.c I := G.drop hi; omega

/-- Count each incidence once, and each private incidence once more. -/
theorem smallCliquePack (U : S α) {k : Nat} (hk : 1 ≤ k) (high : G.High U k)
    (cap : G.CapClique U (k-1)) : ∃ I, I ⊑ U ∧ G.Stable I ∧ G.c U ≤ G.c I * k := by
  obtain ⟨I,s,si,dom,mx⟩ := G.maxStable U
  let R := fun x y => U x ∧ I y ∧ G.sees y x
  let B := fun x y => R x y ∧ ∀ z, I z → G.sees z x → z = y
  have left : G.total (wt U 2) ≤ G.total (fun x => G.c (R x) + G.c (B x)) := by
    apply G.totLe; intro x; by_cases ux : U x
    · rw [point x ux]; obtain ⟨y,iy,yx⟩ := dom ux
      have r : R x y := ⟨ux,iy,yx⟩
      by_cases ex : ∃ z, I z ∧ G.sees z x ∧ z ≠ y
      · obtain ⟨z,iz,zx,zy⟩ := ex
        have := G.ge2 (A:=R x) (x:=z) ⟨ux,iz,zx⟩ r zy; omega
      · have h : B x y := ⟨r,fun z iz zx => Classical.byContradiction (fun ne => ex ⟨z,iz,zx,ne⟩)⟩
        have := G.pos h; have := G.pos r; omega
    · simp [wt,ux]
  have right : G.total (fun y => G.c (fun x => R x y) + G.c (fun x => B x y)) ≤
      G.total (wt I (2*k)) := by
    apply G.totLe; intro y; by_cases iy : I y
    · rw [point y iy]
      have h := G.mono (A:=fun x => R x y) (B:=G.ball U y) (fun _ a => ⟨a.1,a.2.2⟩)
      rw [G.ballCard (s iy)] at h
      have e := high (s iy)
      have b := cap (fun x => B x y) (fun _ a => a.1.1) (fun _ _ a b =>
        G.privateClique s si mx iy ⟨a.1.1,a.2⟩ ⟨b.1.1,b.2⟩)
      omega
    · rw [G.zero (A:=fun x => R x y) (fun _ a => iy a.2.1),
          G.zero (A:=fun x => B x y) (fun _ a => iy a.1.2.1)]
      exact Nat.zero_le _
  rw [G.totWt,G.totAdd,G.flip R,G.flip B,← G.totAdd] at left
  have b := Nat.le_trans left right
  rw [G.totWt,Nat.mul_left_comm] at b
  exact ⟨I,s,si,by omega⟩

end
end DMatch.Graph
